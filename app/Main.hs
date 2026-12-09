import qualified Data.Set as Set
import qualified Data.Tree as DT
import Data.List (subsequences)
import Data.Maybe (listToMaybe, mapMaybe)
import Control.Monad (replicateM)


-- This implements all of Section 4.2 and Section 4.3, albeit the OR rule needs to be optimised if possible
-- Additionally implements classical negation for Section 4.2
data Formula = Prop String 
                | NegProp String 
                |  Formula `And` Formula 
                |  Formula `Or` Formula
                | OrSplit Formula Formula [Set.Set Int]
                |  Formula `IntOr`Formula
                | Dep [Formula] Formula Logic
                | Diamond Formula
                | Box Formula
                | ClassicalNeg Formula
        deriving (Show, Eq)

--Added for classical negation (to be implemented)
data Sign = T | F 
        deriving(Show, Eq)

-- User defined choice, this will be typechecked
-- e.g if user inputs dep(non atomic formula,non atomic formula) but puts logic as Propositional it will give an error saying it is not possible
data Logic = Propositional | Modal  
        deriving(Show, Eq)

data LabelFormula = Signed Sign (Set.Set Int) Formula
        deriving (Show, Eq)


data BranchStatus = Closed | Open [LabelFormula] [(Int,Int)] -- for extracting countermodels 
        deriving (Show, Eq)

data Tree  = Leaf BranchStatus | Node LabelFormula [Tree]
        deriving (Show, Eq)

-- Create labels based on the minimum amount of :
-- how many unique variables there are and
-- how many intuitionistic dijustions are presents in the formula
getVar :: Formula -> [String]
getVar (NegProp x) = [x]
getVar (Prop x) = [x]
getVar (And f1 f2) = getVar f1 ++ getVar f2
getVar (Or f1 f2) = getVar f1 ++ getVar f2
getVar (IntOr f1 f2) = getVar f1 ++ getVar f2
getVar (Dep [] q l) = getVar q
getVar (Dep (f:fs) q l) = getVar f ++ getVar  (Dep (fs) q l)  
getVar (Diamond f) = getVar f
getVar (Box f) = getVar f
getVar (ClassicalNeg f) = getVar f

countIntOr :: Formula -> Int
countIntOr (Prop x) = 0
countIntOr (NegProp x) = 0
countIntOr (And f1 f2) = countIntOr f1 + countIntOr f2
countIntOr (Or f1 f2) = countIntOr f1 + countIntOr f2
countIntOr (IntOr f1 f2) = 1 + countIntOr f1 + countIntOr f2
countIntOr (Dep fs q l) = 2^length fs
countIntOr (Diamond f) = countIntOr f
countIntOr (Box f) = countIntOr f
countIntOr (ClassicalNeg f) = countIntOr f


uniqueVars :: Formula -> [String]
uniqueVars f = Set.toList (Set.fromList $ getVar f)

isModal :: Formula -> Bool
isModal (Box _)      = True
isModal (Diamond _)  = True
isModal (And a b)    = isModal a || isModal b
isModal (Or a b)     = isModal a || isModal b
isModal (IntOr a b)  = isModal a || isModal b
isModal (OrSplit a b _) = isModal a || isModal b
isModal (Dep ps q logic) = if logic == Modal then True else False
isModal _            = False

createLabel :: Formula -> Set.Set Int
createLabel f
  | isModal f = Set.fromList [1 .. 2 ^ countIntOr f]
  | otherwise = Set.fromList [1 .. 2 ^ min (countIntOr f) (length (uniqueVars f))]


createLF :: Formula -> LabelFormula
createLF f = Signed F (createLabel f) f

-- Extract label set from LabelFormula 
getLabelSet :: LabelFormula -> Set.Set Int 
getLabelSet (Signed _ s _) = s

-- The different conditions when a branch can be closed
checkContradiction :: LabelFormula -> [LabelFormula] -> Bool
checkContradiction (Signed sign set _) xs
        | Set.null set && sign == F = True 
checkContradiction (Signed sign set (Prop x)) xs = Set.size set == 1 && (Signed sign set (NegProp x) `elem` xs || Signed (oppSign sign) set (Prop x) `elem` xs)
checkContradiction (Signed sign set (NegProp x)) xs = Set.size set == 1 && (Signed sign set (Prop x) `elem` xs || Signed (oppSign sign) set (NegProp x) `elem` xs)
checkContradiction (Signed F set (Dep fs q l)) xs = Set.size set == 1
checkContradiction _ _ = False


-- Or subset creation
powerSet :: Ord a => Set.Set a -> [Set.Set a]
powerSet s = map Set.fromList $ subsequences (Set.toList s)

-- Split cardinality of 2 creation for Split
powerSet2 :: Ord a => Set.Set a -> [Set.Set a]
powerSet2 s = filter (\x -> length x == 2) $ powerSet s

-- creates combinations of true and false, a truth table
allBools :: Int -> [[Bool]]
allBools n = replicateM n [True, False]

-- g1..gk functions creator based on the number of propositional variables n and the values for each function being True or False
gFunctions :: Int -> [(Int,[Bool])]
gFunctions n = zip [1..2^n] $ allBools n

-- creates a truth table but with label contents
allIndex :: Int -> Set.Set a -> [[a]]
allIndex t set = replicateM t $ Set.toList set

fFunctions :: Int -> Set.Set a -> [(Int, [a])]
fFunctions t set = zip [1..(length $ Set.toList set)^t] $ allIndex t set

-- Negate prop if the g function outputs false
negateF :: Formula -> Formula
negateF (Prop p) = NegProp p
negateF (NegProp p) = Prop p
negateF (Or f1 f2 ) = (negateF f1 ) `And` (negateF f2)
negateF (And f1 f2 ) = (negateF f1 ) `Or` (negateF f2)
negateF (Diamond f) = Box $ negateF f
negateF (Box f) = Diamond $ negateF f
negateF f = f

-- Helper function for checking contradictions
oppSign :: Sign -> Sign
oppSign T = F
oppSign F = T

--typecheck
checkLogic :: Formula -> Bool
checkLogic (Dep fs q Propositional) = all isProposition (q : fs)
  where
    isProposition (Prop _)    = True
    isProposition (NegProp _) = True
    isProposition _           = False
checkLogic (Dep fs q Modal) = all isML (q : fs)
checkLogic (And a b)       = checkLogic a && checkLogic b
checkLogic (Or a b)        = checkLogic a && checkLogic b
checkLogic (IntOr a b)     = checkLogic a && checkLogic b
checkLogic (OrSplit a b _) = checkLogic a && checkLogic b
checkLogic (Box a)         = checkLogic a
checkLogic (Diamond a)     = checkLogic a
checkLogic _               = True

isML :: Formula -> Bool
isML (Dep _ _ _)     = False
isML (IntOr _ _)     = False
isML (OrSplit _ _ _) = False
isML (And a b)       = isML a && isML b
isML (Or a b)        = isML a && isML b
isML (Box a)         = isML a
isML (Diamond a)     = isML a
isML _               = True


-- checking if there is box while diamond is hanging
hasBox :: Formula -> Bool
hasBox (Box _)          = True
hasBox (Diamond f)      = False
hasBox (f `And` g)      = hasBox f || hasBox g
hasBox (f `Or` g)       = hasBox f || hasBox g
hasBox (OrSplit f g _)  = hasBox f || hasBox g
hasBox (f `IntOr` g)    = hasBox f || hasBox g
hasBox (Dep ps q _)     = any (\g -> hasBox g || hasBox (negateF g)) (q : ps)
hasBox (Prop _)         = False
hasBox (NegProp _)      = False


hasBoxLabel :: LabelFormula -> Bool
hasBoxLabel (Signed _ _ f) = hasBox f


-- This function takes four arguments, the formulas that are unproccessed, the formulas that are fully evaluated, relations of worlds, and the maxindex of the labels
-- When a formula is processed it goes into the evaluated table and it keeps going until it is either empty 
-- or it closes the branch if there exists a formula that contradicts with a formula in the evaluated list, the evaluated list is a way to represent all the previous ancestor nodes of that specific branch
tableauxSolve :: [LabelFormula] -> [LabelFormula] -> [(Int,Int)] -> Int -> Tree
tableauxSolve [] evaluated relation maxIndex = Leaf $ Open evaluated relation
tableauxSolve (x:xs) evaluated relation maxIndex
        | checkContradiction x evaluated = Node x $ [Leaf Closed] 
        | otherwise = case x of 


                (Signed F set (ClassicalNeg f)) -> 
                        Node x [tableauxSolve (newX:xs) (x:evaluated) relation maxIndex ]
                                where newX =  (Signed T set f)

                (Signed T set (ClassicalNeg f)) -> 
                        Node x [tableauxSolve (newX:xs) (x:evaluated) relation maxIndex ]
                                where newX =  (Signed F set f)

                (Signed T set (Prop p)) ->
                        if Set.size set == 1
                                then Node x  [tableauxSolve xs (x:evaluated) relation maxIndex]
                        else Node x [tableauxSolve (newXs++xs) (x:evaluated) relation maxIndex]
                                where newXs = [Signed T (Set.singleton s) (Prop p) | s <- Set.toList set ]

                (Signed T set (NegProp p)) ->
                        if Set.size set == 1
                                then Node x  [tableauxSolve xs (x:evaluated) relation maxIndex]
                        else Node x [tableauxSolve (newXs++xs) (x:evaluated) relation maxIndex]
                                where newXs = [Signed T (Set.singleton s) (NegProp p) | s <- Set.toList set ]

                (Signed T set (And f1 f2)) -> Node x [tableauxSolve (lf1:lf2:xs) (x:evaluated) relation maxIndex]
                        where 
                                lf1 = Signed T set f1
                                lf2 = Signed T set f2

                (Signed T set (IntOr f1 f2)) -> Node x [tableauxSolve (lf1:xs) (x:evaluated) relation maxIndex, tableauxSolve (lf2:xs) (x:evaluated) relation maxIndex]
                        where 
                                lf1 = Signed T set f1
                                lf2 = Signed T set f2


                (Signed T set (Or f1 f2)) ->
                                        Node x [ tableauxSolve (Signed T y f1 : Signed T z f2 : xs) (x:evaluated) relation maxIndex | (y,z) <- covers set ]
                                        where 
                                                covers set = [ (y, Set.union (Set.difference set y) extra) | y <- powerSet set , extra <- powerSet y ]


                -- Split and Dep rule
                (Signed T set (Dep (fs) f logic)) -> 
                        if Set.size set == 2
                                then Node x newBranches  --Dep
                                else Node x [tableauxSolve (newXs++xs) (x:evaluated) relation maxIndex]  --Split
                        where 
                                --Split
                                newXs = [Signed T s (Dep (fs) f logic) | s <- powerSet2 set ] 


                                --Dep
                                i1 = Set.toList set !! 0
                                i2 = Set.toList set !! 1

                                newFormulas1 = [[Signed T (Set.singleton i1) p, Signed T (Set.singleton i2) (negateF p)] | p <- fs ]
                                newFormulas2 = [[Signed T (Set.singleton i2) p, Signed T (Set.singleton i1) (negateF p)] | p <- fs ]

                                agreeQ1 = [[Signed T set f]]
                                agreeQ2 = [[Signed T set (negateF f)]]

                                allBranches = newFormulas1 ++ newFormulas2 ++ agreeQ1 ++ agreeQ2



                                newBranches = [tableauxSolve (branch++xs) (x:evaluated) relation maxIndex | branch <- allBranches]
                                                
                                                                                                                        
                -- Prop Rule
                (Signed F set (Prop p)) ->
                        if Set.size set == 1
                                then Node x  [tableauxSolve xs (x:evaluated) relation maxIndex]
                        else Node x [tableauxSolve (newX:xs) (x:evaluated) relation maxIndex | newX <- newXs]
                                where newXs = [Signed F (Set.singleton s) (Prop p) | s <- Set.toList set ]
                                
                --NegProp Rule
                (Signed F set (NegProp p)) ->
                        if Set.size set == 1
                                then Node x [tableauxSolve xs (x:evaluated) relation maxIndex]
                        else Node x [tableauxSolve (newX:xs) (x:evaluated) relation maxIndex | newX <- newXs]
                                where newXs = [Signed F (Set.singleton s) (NegProp p) | s <- Set.toList set ]

                -- Conjunction Rule
                (Signed F set (And f1 f2)) -> Node x [tableauxSolve (lf1:xs) (x:evaluated) relation maxIndex, tableauxSolve (lf2:xs) (x:evaluated) relation maxIndex]
                        where 
                                lf1 = Signed F set f1
                                lf2 = Signed F set f2


                -- Or rule   -lets not evaluate fully Or until its been exhausted
                (Signed F set (Or f1 f2)) -> Node x $ [ tableauxSolve ((Signed F set (OrSplit f1 f2 (powerSet set))):xs) (x:evaluated) relation maxIndex]

                (Signed F set (OrSplit f1 f2 [])) -> Node x [tableauxSolve xs (x:evaluated) relation maxIndex]

                (Signed F set (OrSplit f1 f2 (ss:pset))) -> Node x [tableauxSolve (lf1:rest:xs) (x:evaluated) relation maxIndex,
                                                                tableauxSolve (lf2:rest:xs) (x:evaluated) relation maxIndex]
                                                                where 
                                                                        lf1 =  (Signed F ss f1)
                                                                        lf2 = (Signed F (Set.difference set ss) f2)
                                                                        rest = Signed F set (OrSplit f1 f2 pset)


                -- Intuitionistic disjunction Rule
                (Signed F set (IntOr f1 f2)) -> Node x [tableauxSolve (lf1:lf2:xs) (x:evaluated) relation maxIndex]
                        where 
                                lf1 = Signed F set f1
                                lf2 = Signed F set f2


                -- Split and Dep rule
                (Signed F set (Dep (fs) f logic)) -> 
                        if Set.size set == 2
                                then Node x newBranches  --Dep
                                else Node x [tableauxSolve (newX:xs) (x:evaluated) relation maxIndex| newX <-newXs]  --Split
                        where 
                                --Split
                                newXs = [Signed F s (Dep (fs) f logic) | s <- powerSet2 set ] 


                                --Dep
                                depLast = Signed F set  f
                                negDepLast = Signed F set $ negateF f
                                n = length (fs)
                                g = gFunctions n

                                newBranches = [tableauxSolve (branch k ++ depLast:negDepLast:xs) (x:evaluated) relation maxIndex| k <- [1..length g]]

                                branch k = [ Signed F (Set.singleton s) (if snd(g !! (k-1)) !! (i-1) then f else negateF f)  | (i, f) <- enumF, s <- Set.toList set]

                                enumF = zip [1..n] (fs)
                
                -- Box Rule
                (Signed F set (Box f)) -> Node x newBranches
                                where
                                        t = 2^(countIntOr f)
                                        func = fFunctions t set
                                        newBranches = [tableauxSolve (branch k:xs) (x:evaluated) (relations k ++ relation) newMaxIndex | k <- [1..length func] ]
                                        newMaxIndex = maxIndex + t
                                        branch k = Signed F (Set.fromList [maxIndex+1..maxIndex+t]) f
                                        relations k = [(snd(func !! (k-1)) !! (x-1) ,maxIndex+x) | x <- [1..t]]

                -- Diamond Rule
                (Signed F set (Diamond f)) ->
                                        if any hasBoxLabel xs
                                                then tableauxSolve (xs ++ [x]) evaluated relation maxIndex   -- wait for boxes first
                                                else Node x [tableauxSolve (succs ++ xs) (x:evaluated) relation maxIndex]
                                        where
                                                perWorld = [ [v | (u,v) <- relation, u == w] | w <- Set.toList set ]
                                                succs    = [ Signed F (Set.fromList c) f | c <- sequence perWorld ]


 

extractOpenBranch :: Tree -> Maybe ([LabelFormula],[(Int,Int)])
extractOpenBranch (Leaf (Open xs rs)) = Just (xs,rs)
extractOpenBranch (Leaf Closed)    = Nothing
extractOpenBranch (Node _ children) =
    listToMaybe (mapMaybe extractOpenBranch children)


generateCounterModel :: [LabelFormula] -> [(Int,Int)] -> Either [(Int,String, Int)] ([Int],[(Int,Int)], [(String, [Int])])
generateCounterModel lfs rs = 

                if not (isModal (formula)) 
                -- If true focuses on PL (Truth table)
                then Left [(int, var, if (Signed F (Set.singleton int) (NegProp var) `elem` lfs) || (Signed T (Set.singleton int) (Prop var) `elem` lfs ) then 1 else 0) |  int <- k, var <- vars ]

                -- Modal (Kripke model)
                else  Right  (worlds,relations,valuations)              
                where                  
                        (Signed F set formula) = last lfs 
                        k = Set.toList set
                        vars = uniqueVars formula
                        worlds = Set.toList $ Set.fromList $ k ++ [fst(w) | w <- rs] ++ [snd(w) | w <- rs]
                        relations = rs
                        valuations = [(v, indexes v) | v <- vars]
                        indexes v =  Set.toList $ Set.fromList [ w | w <- worlds , Signed F (Set.singleton w) (NegProp v) `elem` lfs]
                                        


-- A simple CLI way to view the tree
customToDataTree :: Tree -> DT.Tree String
customToDataTree (Leaf Closed)   = DT.Node "Closed" []
customToDataTree (Leaf (Open _ _)) = DT.Node "Open" []
customToDataTree (Node label children) = DT.Node (show label) (map customToDataTree children)


printTree :: Tree -> IO ()
printTree = putStrLn . DT.drawTree . customToDataTree



tableaux :: Formula -> IO ()
tableaux f = if not (checkLogic f)
        then fail "Error: Invalid formula for this logic."
        else do
                let lf = createLF f
                let startMax = if Set.null (getLabelSet lf) then 0 else Set.findMax (getLabelSet lf) 
                let tree = tableauxSolve [lf] [] [] startMax

                putStrLn $ show lf 
                case (extractOpenBranch tree) of
                        Nothing -> putStrLn "Valid: no countermodel"
                        Just (lfs, rs) -> print (generateCounterModel lfs rs)

                --printTree tree             -- you can uncomment this if you want but be aware that it is not intuitive to look at for big branching formulas


-- To run this program, you can run `stack build` first and then `stack run` from the root directory
-- you can make your own formulas in main below and test them out
main :: IO ()
main = do
    let p = Prop "p"
        q = Prop "q"
        np = NegProp "p"
        nq = NegProp "q"

        -- VALID
        v1 = p `Or` np                                        -- excluded middle
        v2 = Box p `Or` Diamond np                            -- []p or <>~p
        v3 = Diamond p `Or` Box np                            -- <>p or []~p
        v4 = Diamond (p `And` nq) `Or` Diamond np `Or` Box q  -- K axiom: [](p->q) -> ([]p -> []q)
        v5 = Box (np `Or` nq) `Or` Diamond p                  -- <>(p&q) -> <>p
        v6 = Diamond (np `Or` nq) `Or` (Box p `And` Box q)    -- [](p&q) -> ([]p & []q)
        v7 = Dep [p] p Modal                                  -- dep(p,p)
        v8 = Dep [p] (p `Or` np) Modal                        -- dep(p, p or ~p): constant is determined by anything
        v9 = Dep [] (Diamond p) Modal  `Or` Diamond p                      -- dep(<>p) or <>p

        -- INVALID
        i1 = Box p                                            -- fails at a world with a ~p successor
        i2 = Diamond p                                        -- fails at a dead end
        i3 = Box p `Or` Box np                                -- world with a p successor and a ~p successor
        i4 = Box np `Or` Box p                                -- same as i3, order swapped (<>p -> []p)
        i5 = Diamond np `Or` p                                -- T axiom: []p -> p fails in K
        i6 = Diamond np `Or` Diamond p                        -- D axiom: []p -> <>p fails at a dead end
        i7 = Box np `Or` Box nq `Or` Diamond (p `And` q)      -- <>p & <>q -> <>(p&q)
        i8 = Dep [] p Modal                                   -- dep(p): p is constant
        i9 = Dep [p] q Modal                                  -- dep(p,q)
        i10 = Dep [] (Box p) Modal                            -- Dep[]

        -- my own tests for classical negation 
        i11 = ClassicalNeg (p `Or` np)                 -- Invalid
        i12 = ClassicalNeg (p `And` np)                -- Valid
        i13 = ClassicalNeg (p `IntOr` np)              -- Invalid
        i14 = ClassicalNeg (Dep [Prop "p1", Prop "p2"] q Propositional)   --  Invalid
        i15 = (ClassicalNeg (Dep [p] q Propositional)) `Or` (Dep [p] q Propositional)    --Valid

    tableaux i14



