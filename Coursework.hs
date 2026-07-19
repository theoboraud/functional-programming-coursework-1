module Coursework where

type Var = String

data Term
  = Variable Var
  | Lambda   Var  Term
  | Apply    Term Term

-- deriving Show

instance Show Term where
  show = pretty

example :: Term
example = Lambda "a" (Lambda "x"
             (Apply (Apply (Lambda "y" (Variable "a")) (Variable "x")) (Variable "b")))

-- Prints a term with \ for lambda, bracketing left/right sides of an application as needed
pretty :: Term -> String
pretty (Variable x) = x
pretty (Lambda x m) = "\\" ++ x ++ ". " ++ pretty m
pretty (Apply m n)  = left m ++ " " ++ right n
  where
    left (Lambda x m') = "(" ++ pretty (Lambda x m') ++ ")"
    left t             = pretty t
    right (Variable x) = x
    right t             = "(" ++ pretty t ++ ")"



------------------------------------------------------------------------------
-------------------------------- ASSIGNMENT 1 --------------------------------
------------------------------------------------------------------------------

-- Build the Church numeral N_i = \f.\x. f(f(...(f x))), i copies of f
numeral :: Int -> Term
numeral i = Lambda "f" (Lambda "x" (build i))
  where
    build 0 = Variable "x"
    build n = Apply (Variable "f") (build (n - 1))



------------------------------------------------------------------------------
-------------------------------- ASSIGNMENT 2 --------------------------------
------------------------------------------------------------------------------

merge :: Ord a => [a] -> [a] -> [a]
merge xs [] = xs
merge [] ys = ys
merge (x:xs) (y:ys)
    | x == y    = x : merge xs ys
    | x <= y    = x : merge xs (y:ys)
    | otherwise = y : merge (x:xs) ys

-- a) Infinite list of variables: a, b, [...] z, a1, b1, [...] z1, a2, [...]
variables :: [Var]
variables = [ [c] | c <- ['a'..'z'] ]
         ++ [ c : show n | n <- [1..], c <- ['a'..'z'] ]

-- b) Removes every element in list ys from list xs
filterVariables :: [Var] -> [Var] -> [Var]
filterVariables xs ys = [ x | x <- xs, x `notElem` ys ]

-- c) First variable from the infinite list 'variables' not already used in the given input list
fresh :: [Var] -> Var
fresh used' = head (filterVariables variables used')

-- d) All variable names in a given Term, sorted and with no duplicates
used :: Term -> [Var]
used (Variable x) = [x]
used (Lambda x m) = merge [x] (used m)
used (Apply m n)  = merge (used m) (used n)



------------------------------------------------------------------------------
-------------------------------- ASSIGNMENT 3 --------------------------------
------------------------------------------------------------------------------

-- a) Rename x y m = M[y/x]
rename :: Var -> Var -> Term -> Term
rename x y (Variable z)
  | z == x    = Variable y
  | otherwise = Variable z
rename x y (Lambda z m)
  | z == x    = Lambda z m
  | otherwise = Lambda z (rename x y m)
rename x y (Apply m n) = Apply (rename x y m) (rename x y n)

-- b) Substitute x n m = M[N/x]
-- If x is bound in m, then the substitution does not occur in that part of m 
-- If n contains variables that are bound in m, then those variables must be renamed to avoid capture
substitute :: Var -> Term -> Term -> Term
substitute x n (Variable y)
  | y == x    = n
  | otherwise = Variable y
substitute x n (Lambda y m)
  | y == x    = Lambda y m
  | otherwise = Lambda z (substitute x n (rename y z m))
  where
    z = fresh (merge (used m) (merge (used n) [x]))
substitute x n (Apply m1 m2) =
  Apply (substitute x n m1) (substitute x n m2)



------------------------------------------------------------------------------
-------------------------------- ASSIGNMENT 4 --------------------------------
------------------------------------------------------------------------------

-- a) All one-step reducts of a Term, with the outermost redex listed first so results come out leftmost-outermost
beta :: Term -> [Term]
beta (Variable _) = []
beta (Lambda x m) = [ Lambda x m' | m' <- beta m ]
beta (Apply (Lambda x m) n) =
  substitute x n m
  : [ Apply (Lambda x m') n | m' <- beta m ]
 ++ [ Apply (Lambda x m)  n' | n' <- beta n ]
beta (Apply m n) =
  [ Apply m' n | m' <- beta m ]
  ++ [ Apply m n' | n' <- beta n ]

-- b) Repeatedly takes the first (leftmost-outermost) reduct until none remains
normalize :: Term -> [Term]
normalize m = m : case beta m of
                     []     -> []
                     (m':_) -> normalize m'

normal :: Term -> Term
normal m = case beta m of
             []     -> m
             (m':_) -> normal m'

-- c) i. Beta/normalize/normal above already implement normal-order reduction, since beta lists the outermost redex first

-- c) ii. Applicative-order versions: same shape as beta, but the redex case lists reducts found inside m and n before the top-level reduct, giving leftmost-innermost order
a_beta :: Term -> [Term]
a_beta (Variable _) = []
a_beta (Lambda x m) = [ Lambda x m' | m' <- a_beta m ]
a_beta (Apply (Lambda x m) n) =
  [ Apply (Lambda x m') n | m' <- a_beta m ]
  ++ [ Apply (Lambda x m)  n' | n' <- a_beta n ]
  ++ [ substitute x n m ]
a_beta (Apply m n) =
  [ Apply m' n | m' <- a_beta m ]
  ++ [ Apply m n' | n' <- a_beta n ]

a_normalize :: Term -> [Term]
a_normalize m = m : case a_beta m of
                       []     -> []
                       (m':_) -> a_normalize m'

a_normal :: Term -> Term
a_normal m = case a_beta m of
               []     -> m
               (m':_) -> a_normal m'

-- c) iii. (\x. x x) ((\y.y) ((\y.y) z)): normal-order duplicates the unreduced argument (5 steps), applicative-order reduces it once first (3 steps)
example1 :: Term
example1 =
  Apply (Lambda "x" (Apply (Variable "x") (Variable "x"))) innerM
  where
    innerM = Apply (Lambda "y" (Variable "y"))
                    (Apply (Lambda "y" (Variable "y")) (Variable "z"))

-- normal-order: 5 steps | applicative-order: 3 steps

-- c.iv) (\x. \y. y) (numeral 2 applied to numeral 2): normal-order discards the unused argument unevaluated (1 step), applicative-order must fully reduce it first (6 steps)
example2 :: Term
example2 =
  Apply (Lambda "x" (Lambda "y" (Variable "y")))
        (Apply (numeral 2) (numeral 2))

-- normal-order: 1 step | applicative-order: 6 steps



------------------------------------------------------------------------------
----------------------------------- TESTS ------------------------------------
------------------------------------------------------------------------------

-- Boolean tests for each assignment, and a global test that checks all assignments

-- Assignment 1
test_numeral_0 :: Bool
test_numeral_0 = pretty (numeral 0) == "\\f. \\x. x"

test_numeral_1 :: Bool
test_numeral_1 = pretty (numeral 1) == "\\f. \\x. f x"

test_numeral_2 :: Bool
test_numeral_2 = pretty (numeral 2) == "\\f. \\x. f (f x)"

assignment1_tests :: [Bool]
assignment1_tests = [test_numeral_0, test_numeral_1, test_numeral_2]

-- Assignment 2
test_variables :: Bool
test_variables =
  [variables !! i | i <- [0,1,25,26,27,100,3039]]
    == ["a","b","z","a1","b1","w3","x116"]

test_filterVariables :: Bool
test_filterVariables =
  filterVariables ["y","z","a1","a2"] ["y","a1","a3"] == ["z","a2"]

test_fresh :: Bool
test_fresh = fresh ["a","b","x"] == "c"

test_used :: Bool
test_used = used example == ["a","b","x","y"]

test_fresh_used :: Bool
test_fresh_used = fresh (used example) == "c"

assignment2_tests :: [Bool]
assignment2_tests =
  [test_variables, test_filterVariables, test_fresh, test_used, test_fresh_used]

-- Assignment 3
test_rename :: Bool
test_rename = pretty (rename "b" "z" example) == "\\a. \\x. (\\y. a) x z"

test_substitute :: Bool
test_substitute =
  pretty (substitute "b" (numeral 0) example)
    == "\\c. \\a. (\\a. c) a (\\f. \\x. x)"

assignment3_tests :: [Bool]
assignment3_tests = [test_rename, test_substitute]

-- Assignment 4
test_beta :: Bool
test_beta =
  map pretty (beta (Apply example (numeral 1)))
    == ["\\c. (\\b. \\f. \\x. f x) c b", "(\\a. \\x. a b) (\\f. \\x. f x)"]

test_normal :: Bool
test_normal =
  pretty (normal (Apply (numeral 2) (numeral 2)))
    == "\\a. \\b. a (a (a (a b)))"

test_example1_normal_steps :: Bool
test_example1_normal_steps = length (normalize example1) - 1 == 5

test_example1_applicative_steps :: Bool
test_example1_applicative_steps = length (a_normalize example1) - 1 == 3

test_example1_same_answer :: Bool
test_example1_same_answer = pretty (normal example1) == pretty (a_normal example1)

test_example2_normal_steps :: Bool
test_example2_normal_steps = length (normalize example2) - 1 == 1

test_example2_applicative_steps :: Bool
test_example2_applicative_steps = length (a_normalize example2) - 1 == 6

assignment4_tests :: [Bool]
assignment4_tests =
  [ test_beta, test_normal
  , test_example1_normal_steps, test_example1_applicative_steps
  , test_example1_same_answer
  , test_example2_normal_steps, test_example2_applicative_steps
  ]

-- Global test results
allTests :: [Bool]
allTests = assignment1_tests ++ assignment2_tests ++ assignment3_tests ++ assignment4_tests

allTestsPass :: Bool
allTestsPass = and allTests