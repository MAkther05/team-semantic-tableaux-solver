import qualified Data.Set as Set
import qualified Data.Tree as DT
import Data.List (subsequences)
import Data.Maybe (listToMaybe, mapMaybe)

-- Definition of Formula outlined in 2.1 extended with `Intuitionistic OR` and `Dependence Logic` assuming Negating Normal Form
data Formula = PropVar String 
                | NegPropVar String 
                |  Formula `And` Formula 
                |  Formula `Or` Formula
                | OrSplit Formula Formula [Set.Set Int]
                |  Formula `IntOr`Formula
                | Dep [String]
                deriving (Show, Eq)

data LabelFormula = Label (Set.Set Int) Formula
        deriving (Show, Eq)

data BranchStatus = Closed | Open [LabelFormula]
        deriving (Show, Eq)

data Tree  = Leaf BranchStatus | Node LabelFormula [Tree]
        deriving (Show, Eq)


-- Create labels based on the minimum amount of :
-- how many unique variables there are and
-- how many intuitionistic dijustions are presents in the formula
getVar :: Formula -> [String]
getVar (NegPropVar x) = [x]
getVar (PropVar x) = [x]
getVar (And f1 f2) = getVar f1 ++ getVar f2
getVar (Or f1 f2) = getVar f1 ++ getVar f2
getVar (IntOr f1 f2) = getVar f1 ++ getVar f2

countIntOr :: Formula -> Int
countIntOr (PropVar x) = 0
countIntOr (NegPropVar x) = 0
countIntOr (And f1 f2) = countIntOr f1 + countIntOr f2
countIntOr (Or f1 f2) = countIntOr f1 + countIntOr f2
countIntOr (IntOr f1 f2) = 1 + countIntOr f1 + countIntOr f2


uniqueVars :: Formula -> [String]
uniqueVars f = Set.toList (Set.fromList $ getVar f)

createLabel :: Formula -> Set.Set Int
createLabel f = Set.fromList [1..2^k]
        where k = (min(countIntOr f) (length $ uniqueVars f))


createLF :: Formula -> LabelFormula
createLF f = Label (createLabel f) f



-- The different conditions when a branch can be closed
checkContradiction :: LabelFormula -> [LabelFormula] -> Bool
checkContradiction (Label set _) xs
        | Set.null set = True 
checkContradiction (Label set (PropVar x)) xs = Set.size set == 1 && Label set (NegPropVar x) `elem` xs 
checkContradiction (Label set (NegPropVar x)) xs = Set.size set == 1 && Label set (PropVar x) `elem` xs 
checkContradiction _ _ = False


-- Or subset creation
powerSet :: Ord a => Set.Set a -> [Set.Set a]
powerSet s = map Set.fromList $ subsequences (Set.toList s)

-- Split cardinality of 2 creation for Split
powerSet2 :: Ord a => Set.Set a -> [Set.Set a]
powerSet2 s = map Set.fromList $ filter (\x -> length x == 2) $ subsequences (Set.toList s)


-- This function takes two arguments, the formulas that are unproccessed and the formulas that are fully evaluated
-- When a formula is processed it goes into the evaluated table and it keeps going until it is either empty 
-- or it closes the branch if there exists a formula that contradicts with a formula in the evaluated list, the evaluated list is a way to represent all the previous ancestor nodes of that specific branch
tableauxSolve :: [LabelFormula] -> [LabelFormula] -> Tree
tableauxSolve [] evaluated = Leaf $ Open evaluated
tableauxSolve (x:xs) evaluated 
        | checkContradiction x evaluated = Node x $ [Leaf Closed] 
        | otherwise = case x of 
                -- Prop Rule
                (Label set (PropVar p)) ->
                        if Set.size set == 1
                                then Node x  [tableauxSolve xs (x:evaluated)]
                        else Node x [tableauxSolve (newX:xs) (x:evaluated) | newX <- newXs]
                                where newXs = [Label (Set.singleton s) (PropVar p) | s <- Set.toList set ]
                                
                --NegProp Rule
                (Label set (NegPropVar p)) ->
                        if Set.size set == 1
                                then Node x [tableauxSolve xs (x:evaluated)]
                        else Node x [tableauxSolve (newX:xs) (x:evaluated) | newX <- newXs]
                                where newXs = [Label (Set.singleton s) (NegPropVar p) | s <- Set.toList set ]

                -- Conjunction Rule
                (Label set (And f1 f2)) -> Node x [tableauxSolve (lf1:xs) (x:evaluated), tableauxSolve (lf2:xs) (x:evaluated)  ]
                        where 
                                lf1 = Label set f1
                                lf2 = Label set f2


                -- Or rule   -lets not evaluate fully Or until its been exhausted
                (Label set (Or f1 f2)) -> Node x $ [ tableauxSolve ((Label set (OrSplit f1 f2 (powerSet set))):xs) (x:evaluated)]

                (Label set (OrSplit f1 f2 [])) -> Node x [tableauxSolve xs (x:evaluated)]

                (Label set (OrSplit f1 f2 (ss:pset))) -> Node x [tableauxSolve (lf1:rest:xs) (x:evaluated),
                                                                tableauxSolve (lf2:rest:xs) (x:evaluated)]
                                                                where 
                                                                        lf1 =  (Label ss f1)
                                                                        lf2 = (Label (Set.difference set ss) f2)
                                                                        rest = Label set (OrSplit f1 f2 pset)


                -- Intuitionistic disjunction Rule
                (Label set (IntOr f1 f2)) -> Node x [tableauxSolve (lf1:lf2:xs) (x:evaluated)]
                        where 
                                lf1 = Label set f1
                                lf2 = Label set f2


                -- Split and Dep rule
                (Label set (Dep [var])) -> 
                        if Set.size set == 2
                                then Node x [tableauxSolve (xs) (x:evaluated)]  -- Not implemented - Placeholder for PL Dep rule
                        
                        else 
                                Node x [tableauxSolve (newX:xs) (x:evaluated) | newX <-newXs] 
                                where newXs = [Label s (Dep [var]) | s <- powerSet2 set ] 


-- checkValidity :: Tree -> Bool
-- checkValidity (Leaf  (Open xs)) = False
-- checkValidity (Leaf Closed) = True
-- checkValidity (Node lf children ) = all checkValidity children


extractOpenBranch :: Tree -> Maybe [LabelFormula]
extractOpenBranch (Leaf (Open xs)) = Just xs
extractOpenBranch (Leaf Closed)    = Nothing
extractOpenBranch (Node _ children) =
    listToMaybe (mapMaybe extractOpenBranch children)

generateCounterModel :: [LabelFormula] -> [(Int,String, Int)]
generateCounterModel lfs = [(int, var, if Label (Set.singleton int) (NegPropVar var) `elem` lfs then 1 else 0) |  int <- k, var <- vars ]
                                where 
                                        (Label set formula) = last lfs 
                                        k = Set.toList set
                                        vars = uniqueVars formula
                                        





-- A simple CLI way to view the tree
customToDataTree :: Tree -> DT.Tree String
customToDataTree (Leaf Closed)   = DT.Node "Closed" []
customToDataTree (Leaf (Open _)) = DT.Node "Open" []
customToDataTree (Node label children) = DT.Node (show label) (map customToDataTree children)


printTree :: Tree -> IO ()
printTree = putStrLn . DT.drawTree . customToDataTree

-- To run this program, you can run `runghc main.hs` from the directory containing the file
-- you can make your own formulas in main below and test them out
-- if you want to output the tree for formula and it's countermodel if formula isn't valid then run `runghc main.hs > output.txt`
main :: IO ()
main = do
    let f1 = (PropVar "p" `And` NegPropVar "q") `IntOr` (NegPropVar "p")
    let f2 = (PropVar "p" `And` NegPropVar "p")
    let f3 = (PropVar "p" `IntOr` NegPropVar "q") `And` (PropVar "r" `IntOr` NegPropVar "s") 
    let f4 = (PropVar "p" `IntOr` NegPropVar "p")
    let f5 = (PropVar "p" `Or` NegPropVar "p")
    let f6 = (PropVar "p" `Or` NegPropVar "q")
    let f7 = (PropVar "p" `Or` NegPropVar "p") `And`(PropVar "q" `Or` NegPropVar "q")
    let f8 = (((PropVar "p" `And` NegPropVar "q") `IntOr` (PropVar "r" `And` PropVar "s"))`And`((NegPropVar "t" `IntOr` PropVar "u")`And` (PropVar "v" `And` NegPropVar "w")))`IntOr`(((PropVar "x" `And` NegPropVar "y")`And` (PropVar "z" `IntOr` NegPropVar "a"))`And`((PropVar "b" `IntOr` PropVar "c")`And` (NegPropVar "d" `And` PropVar "e")))`And`(((PropVar "f" `IntOr` NegPropVar "g")`And` (PropVar "h" `And` NegPropVar "i"))`IntOr`((PropVar "j" `And` PropVar "k")`And` (NegPropVar "l" `IntOr` PropVar "m")))`And`(((PropVar "n" `And` NegPropVar "o")`IntOr` (PropVar "p2" `And` PropVar "q2"))`And`((NegPropVar "r2" `And` PropVar "s2")`IntOr` (PropVar "t2" `And` NegPropVar "u2"))) `IntOr`(((PropVar "v2" `And` PropVar "w2")`And` (NegPropVar "x2" `IntOr` PropVar "y2"))`And`((PropVar "z2" `IntOr` NegPropVar "a2")`And` (PropVar "b2" `And` NegPropVar "c2")))`And` (((PropVar "d2" `And` PropVar "e2")`IntOr` (NegPropVar "f2" `And` PropVar "g2"))`And`((PropVar "h2" `IntOr` NegPropVar "i2")`And` (PropVar "j2" `And` NegPropVar "k2")))
    let lf = createLF f6
    let tree = tableauxSolve [lf] []

    printTree tree
    case (extractOpenBranch tree) of
         Nothing -> putStrLn "Valid: no countermodel"
         Just branch -> print (generateCounterModel branch)



