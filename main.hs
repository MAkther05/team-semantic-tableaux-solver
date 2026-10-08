import qualified Data.Set as Set
import qualified Data.Tree as DT

-- Definition of Formula outlined in 2.1 extended with Intuitionistic OR assuming Negating Normal Form 
data Formula = PropVar String 
                | NegPropVar String 
                |  Formula `And` Formula 
                |  Formula `Or` Formula
                |  Formula `IntOr`Formula
                deriving (Show, Eq)

data LabelFormula = Label (Set.Set Int) Formula
        deriving (Show, Eq)

data BranchStatus = Closed | Open
        deriving (Show, Eq)

data Tree  = Leaf BranchStatus | Node LabelFormula [Tree]
        deriving (Show, Eq)


-- Create labels based on the minimum amount of :
-- how many unique variables there are and
-- how many intuitionistic dijustions are presents in the formula

countVar :: Formula -> [String]
countVar (NegPropVar x) = [x]
countVar (PropVar x) = [x]
countVar (And f1 f2) = countVar f1 ++ countVar f2
countVar (Or f1 f2) = countVar f1 ++ countVar f2
countVar (IntOr f1 f2) = countVar f1 ++ countVar f2

countIntOr :: Formula -> Int
countIntOr (PropVar x) = 0
countIntOr (NegPropVar x) = 0
countIntOr (And f1 f2) = countIntOr f1 + countIntOr f2
countIntOr (Or f1 f2) = countIntOr f1 + countIntOr f2
countIntOr (IntOr f1 f2) = 1 + countIntOr f1 + countIntOr f2


uniqueVars :: Formula -> Int
uniqueVars f = length $ Set.toList (Set.fromList $ countVar f)

createLabel :: Formula -> Set.Set Int
createLabel f = Set.fromList [1..2^k]
        where k = (min(countIntOr f) (uniqueVars f))


createLF :: Formula -> LabelFormula
createLF f = Label (createLabel f) f



-- The different conditions when a branch can be closed
checkContradiction :: LabelFormula -> [LabelFormula] -> Bool
checkContradiction (Label set _) xs
        | Set.null set = True 
checkContradiction (Label set (PropVar x)) xs = Set.size set == 1 && Label set (NegPropVar x) `elem` xs 
checkContradiction (Label set (NegPropVar x)) xs = Set.size set == 1 && Label set (PropVar x) `elem` xs 
checkContradiction _ _ = False


-- This function takes two arguments, the formulas that are unproccessed and the formulas that are fully evaluated
-- When a formula is processed it goes into the evaluated table and it keeps going until it is either empty 
-- or it closes the branch if there exists a formula that contradicts with a formula in the evaluated list, the evaluated list is a way to represent all the previous ancestor nodes of that specific branch
tableauxSolve :: [LabelFormula] -> [LabelFormula] -> Tree
tableauxSolve [] evaluated = Leaf Open 
tableauxSolve (x:xs) evaluated 
        | checkContradiction x evaluated = Node x $ [Leaf Closed] 
        | otherwise = case x of 
                -- Prop Rule
                (Label set (PropVar p)) ->
                        if Set.size set == 1
                                then Node x  [tableauxSolve xs (x:evaluated)]
                        else Node x [tableauxSolve (newX:xs) (x:evaluated) | newX <- newXs]
                                where newXs = [Label (Set.fromList [s]) (PropVar p) | s <- Set.toList set ]
                                
                --NegProp Rule
                (Label set (NegPropVar p)) ->
                        if Set.size set == 1
                                then Node x [tableauxSolve xs (x:evaluated)]
                        else Node x [tableauxSolve (newX:xs) (x:evaluated) | newX <- newXs]
                                where newXs = [Label (Set.fromList [s]) (NegPropVar p) | s <- Set.toList set ]

                -- Conjunction Rule
                (Label set (And f1 f2)) -> Node x [tableauxSolve (lf1:xs) (x:evaluated), tableauxSolve (lf2:xs) (x:evaluated)  ]
                        where 
                                lf1 = Label set f1
                                lf2 = Label set f2

                -- (Label set (Or f1 f2) ->) -- to be implemented

                -- Intuitionistic disjunction Rule
                (Label set (IntOr f1 f2)) -> Node x [tableauxSolve (lf1:lf2:xs) (x:evaluated)]
                        where 
                                lf1 = Label set f1
                                lf2 = Label set f2

                
                                
--checkValidity :: Tree -> String  -- to be implemented

-- A simple CLI way to view the tree
customToDataTree :: Tree -> DT.Tree String
customToDataTree (Leaf status) = DT.Node (show status) []
customToDataTree (Node label children) = DT.Node (show label) (map customToDataTree children)


printTree :: Tree -> IO ()
printTree = putStrLn . DT.drawTree . customToDataTree

-- To run this program, you can run `runghc main.hs` from the directory containing the file
-- you can make your own formulas in main below and test them out
-- if you want to output the tree for formula then run `runghc main.hs > output.txt`
main :: IO ()
main = do
    let f1 = (PropVar "p" `And` NegPropVar "q") `IntOr` (NegPropVar "p")
    let f2 = (PropVar "p" `And` NegPropVar "p")
    let f3 = (PropVar "p" `IntOr` NegPropVar "q") `And` (PropVar "r" `IntOr` NegPropVar "s") 
    let f4 = (PropVar "p" `IntOr` NegPropVar "p")
    let lf = createLF f4
    let tree = tableauxSolve [lf] []

    printTree tree



