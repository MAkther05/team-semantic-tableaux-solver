import qualified Data.Set as Set
import qualified Data.Tree as DT
import Data.List (subsequences)
import Data.Maybe (listToMaybe, mapMaybe)
import Control.Monad (replicateM)

-- Definition of Formula outlined in 2.1 extended with `Intuitionistic OR` and `Dependence Logic` and the Modal Logic assuming Negating Normal Form
-- Currently this implements all of 4.2 and Box rule of 4.3
data Formula = Prop String 
                | NegProp String 
                |  Formula `And` Formula 
                |  Formula `Or` Formula
                | OrSplit Formula Formula [Set.Set Int]
                |  Formula `IntOr`Formula
                | PLDep [Formula] Formula
                | Diamond Formula
                | Box Formula
                deriving (Show, Eq)


data LabelFormula = Label (Set.Set Int) Formula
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
getVar (PLDep [] q) = getVar q
getVar (PLDep (p:ps) q) = getVar p ++ getVar  (PLDep (ps) q)  
getVar (Diamond f) = getVar f
getVar (Box f) = getVar f

countIntOr :: Formula -> Int
countIntOr (Prop x) = 0
countIntOr (NegProp x) = 0
countIntOr (And f1 f2) = countIntOr f1 + countIntOr f2
countIntOr (Or f1 f2) = countIntOr f1 + countIntOr f2
countIntOr (IntOr f1 f2) = 1 + countIntOr f1 + countIntOr f2
countIntOr (PLDep ps q) = 2^length ps
countIntOr (Diamond f) = countIntOr f
countIntOr (Box f) = countIntOr f


uniqueVars :: Formula -> [String]
uniqueVars f = Set.toList (Set.fromList $ getVar f)

isModal :: Formula -> Bool
isModal (Box _)      = True
isModal (Diamond _)  = True
isModal (And a b)    = isModal a || isModal b
isModal (Or a b)     = isModal a || isModal b
isModal (IntOr a b)  = isModal a || isModal b
isModal (OrSplit a b _) = isModal a || isModal b
isModal (PLDep ps q) = any isModal ps || isModal q
isModal _            = False

createLabel :: Formula -> Set.Set Int
createLabel f
  | isModal f = Set.fromList [1 .. 2 ^ countIntOr f]
  | otherwise = Set.fromList [1 .. 2 ^ min (countIntOr f) (length (uniqueVars f))]


createLF :: Formula -> LabelFormula
createLF f = Label (createLabel f) f

-- Extract label set from LabelFormula 
getLabelSet :: LabelFormula -> Set.Set Int 
getLabelSet (Label s _) = s

-- The different conditions when a branch can be closed
checkContradiction :: LabelFormula -> [LabelFormula] -> Bool
checkContradiction (Label set _) xs
        | Set.null set = True 
checkContradiction (Label set (Prop x)) xs = Set.size set == 1 && Label set (NegProp x) `elem` xs 
checkContradiction (Label set (NegProp x)) xs = Set.size set == 1 && Label set (Prop x) `elem` xs 
checkContradiction (Label set (PLDep ps q)) xs = Set.size set == 1
checkContradiction _ _ = False


-- Or subset creation
powerSet :: Ord a => Set.Set a -> [Set.Set a]
powerSet s = map Set.fromList $ subsequences (Set.toList s)

-- Split cardinality of 2 creation for Split
powerSet2 :: Ord a => Set.Set a -> [Set.Set a]
powerSet2 s = filter (\x -> length x == 2) $ powerSet s


allBools :: Int -> [[Bool]]
allBools n = replicateM n [True, False]

-- g1..gk functions creator based on the number of propositional variables n and the values for each function being True or False
gFunctions :: Int -> [(Int,[Bool])]
gFunctions n = zip [1..2^n] $ allBools n


allIndex :: Int -> Set.Set a -> [[a]]
allIndex t set = replicateM t $ Set.toList set

fFunctions :: Int -> Set.Set a -> [(Int, [a])]
fFunctions t set = zip [1..(length $ Set.toList set)^t] $ allIndex t set

-- Negate prop if the g function outputs false
negProp :: Formula -> Formula
negProp (Prop p) = NegProp p
negProp (NegProp p) = Prop p
negProp (Or f1 f2 ) = (negProp f1 ) `And` (negProp f2)
negProp (And f1 f2 ) = (negProp f1 ) `Or` (negProp f2)
negProp f = f


-- This function takes four arguments, the formulas that are unproccessed, the formulas that are fully evaluated, relations of worlds, and the maxindex of the labels
-- When a formula is processed it goes into the evaluated table and it keeps going until it is either empty 
-- or it closes the branch if there exists a formula that contradicts with a formula in the evaluated list, the evaluated list is a way to represent all the previous ancestor nodes of that specific branch
tableauxSolve :: [LabelFormula] -> [LabelFormula] -> [(Int,Int)] -> Int -> Tree
tableauxSolve [] evaluated relation maxIndex = Leaf $ Open evaluated relation
tableauxSolve (x:xs) evaluated relation maxIndex
        | checkContradiction x evaluated = Node x $ [Leaf Closed] 
        | otherwise = case x of 
                -- Prop Rule
                (Label set (Prop p)) ->
                        if Set.size set == 1
                                then Node x  [tableauxSolve xs (x:evaluated) relation maxIndex]
                        else Node x [tableauxSolve (newX:xs) (x:evaluated) relation maxIndex | newX <- newXs]
                                where newXs = [Label (Set.singleton s) (Prop p) | s <- Set.toList set ]
                                
                --NegProp Rule
                (Label set (NegProp p)) ->
                        if Set.size set == 1
                                then Node x [tableauxSolve xs (x:evaluated) relation maxIndex]
                        else Node x [tableauxSolve (newX:xs) (x:evaluated) relation maxIndex | newX <- newXs]
                                where newXs = [Label (Set.singleton s) (NegProp p) | s <- Set.toList set ]

                -- Conjunction Rule
                (Label set (And f1 f2)) -> Node x [tableauxSolve (lf1:xs) (x:evaluated) relation maxIndex, tableauxSolve (lf2:xs) (x:evaluated) relation maxIndex]
                        where 
                                lf1 = Label set f1
                                lf2 = Label set f2


                -- Or rule   -lets not evaluate fully Or until its been exhausted
                (Label set (Or f1 f2)) -> Node x $ [ tableauxSolve ((Label set (OrSplit f1 f2 (powerSet set))):xs) (x:evaluated) relation maxIndex]

                (Label set (OrSplit f1 f2 [])) -> Node x [tableauxSolve xs (x:evaluated) relation maxIndex]

                (Label set (OrSplit f1 f2 (ss:pset))) -> Node x [tableauxSolve (lf1:rest:xs) (x:evaluated) relation maxIndex,
                                                                tableauxSolve (lf2:rest:xs) (x:evaluated) relation maxIndex]
                                                                where 
                                                                        lf1 =  (Label ss f1)
                                                                        lf2 = (Label (Set.difference set ss) f2)
                                                                        rest = Label set (OrSplit f1 f2 pset)


                -- Intuitionistic disjunction Rule
                (Label set (IntOr f1 f2)) -> Node x [tableauxSolve (lf1:lf2:xs) (x:evaluated) relation maxIndex]
                        where 
                                lf1 = Label set f1
                                lf2 = Label set f2


                -- Split and Dep rule
                (Label set (PLDep (ps) f)) -> 
                        if Set.size set == 2
                                then Node x newBranches  --PL dep
                                else Node x [tableauxSolve (newX:xs) (x:evaluated) relation maxIndex| newX <-newXs]  --Split
                        where 
                                --Split
                                newXs = [Label s (PLDep (ps) f) | s <- powerSet2 set ] 


                                --PLDep
                                depLast = Label set  f
                                negDepLast = Label set $ negProp f
                                n = length (ps)
                                g = gFunctions n

                                newBranches = [tableauxSolve (branch k ++ depLast:negDepLast:xs) (x:evaluated) relation maxIndex| k <- [1..length g]]

                                branch k = [ Label (Set.singleton s) (if snd(g !! (k-1)) !! (i-1) then p else negProp p)  | (i, p) <- enumP, s <- Set.toList set]

                                enumP = zip [1..n] (ps)
                
                -- Box Rule
                (Label set (Box f)) -> Node x newBranches
                                where
                                        t = 2^(countIntOr f)
                                        func = fFunctions t set
                                        newBranches = [tableauxSolve (branch k:xs) (x:evaluated) (relations k ++ relation) newMaxIndex | k <- [1..length func] ]
                                        newMaxIndex = maxIndex + t
                                        branch k = Label (Set.fromList [maxIndex+1..maxIndex+t]) f
                                        relations k = [(snd(func !! (k-1)) !! (x-1) ,maxIndex+x) | x <- [1..t]]



 

extractOpenBranch :: Tree -> Maybe ([LabelFormula],[(Int,Int)])
extractOpenBranch (Leaf (Open xs rs)) = Just (xs,rs)
extractOpenBranch (Leaf Closed)    = Nothing
extractOpenBranch (Node _ children) =
    listToMaybe (mapMaybe extractOpenBranch children)


generateCounterModel :: [LabelFormula] -> [(Int,Int)] -> Either [(Int,String, Int)] ([Int],[(Int,Int)], [(String, [Int])])
generateCounterModel lfs rs = 

                if rs == [] 
                -- If true focuses on PL (Truth table)
                then Left [(int, var, if Label (Set.singleton int) (NegProp var) `elem` lfs then 1 else 0) |  int <- k, var <- vars ]

                -- Modal (Kripke model)
                else  Right  (worlds,relations,valuations)              
                where                  
                        (Label set formula) = last lfs 
                        k = Set.toList set
                        vars = uniqueVars formula
                        worlds = Set.toList $ Set.fromList $ k ++ [fst(w) | w <- rs] ++ [snd(w) | w <- rs]
                        relations = rs
                        valuations = [(v, indexes v) | v <- vars]
                        indexes v =  Set.toList $ Set.fromList [ w | w <- worlds , Label (Set.singleton w) (NegProp v) `elem` lfs]
                                        


-- A simple CLI way to view the tree
customToDataTree :: Tree -> DT.Tree String
customToDataTree (Leaf Closed)   = DT.Node "Closed" []
customToDataTree (Leaf (Open _ _)) = DT.Node "Open" []
customToDataTree (Node label children) = DT.Node (show label) (map customToDataTree children)


printTree :: Tree -> IO ()
printTree = putStrLn . DT.drawTree . customToDataTree


-- To run this program, you can run `runghc main.hs` from the directory containing the file
-- you can make your own formulas in main below and test them out
-- if you want to output the tree for formula and it's countermodel if formula isn't valid then run `runghc main.hs > output.txt`
main :: IO ()
main = do
    let f0 = PLDep [] (Prop "p")
    let f1 = PLDep [Prop "p"] (Prop "p")
    let f2 = PLDep [Prop "p"] (Prop "q") `And` PLDep [Prop "q"] (Prop "p")
    let f3 = PLDep [Prop "p"] (Prop "q") `Or` PLDep [Prop "q"] (Prop "p")
    let f4 = PLDep [Prop "p"] (Prop "p") `Or` PLDep [Prop "p"] (Prop "p")
    let f5 = PLDep [Prop "p"] (Prop "r")
    let f6 = PLDep [Prop "p"] (Prop "q") `Or` PLDep [Prop "q"] (Prop "r") `Or` PLDep [Prop "r"] (Prop "p")
    let f8 = PLDep [Prop "p", Prop "q"] (Prop "p2")
    let f7 = Prop "p" `And` NegProp "p" 





    let f8 = Box $ f0
    let lf = createLF f8
    let startMax = if Set.null (getLabelSet lf) then 0 else Set.findMax (getLabelSet lf) 
    let tree = tableauxSolve [lf] [] [] startMax

    putStrLn $ show lf 
    printTree tree
    case (extractOpenBranch tree) of
         Nothing -> putStrLn "Valid: no countermodel"
         Just (lfs, rs) -> print (generateCounterModel lfs rs)



