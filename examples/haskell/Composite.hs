-- runghc examples/haskell/Composite.hs
-- Independent finite checks for f=X^e (X^2-c)^3. All arithmetic is integral.
import Data.List (nub, sort, genericLength)

prime :: Integer -> Bool
prime n = n >= 2 && all ((/=0) . mod n) [2..n-1]
check :: Integer -> Integer -> Integer -> [Integer] -> Integer -> IO ()
check q e c steps expected = do
  let m = product steps
      d = e + 6
      field = [0..q-1]
      f x = x^e * (x*x-c)^(3::Integer) `mod` q
      units = [x | x <- field, f x /= 0]
      pts = genericLength [() | x <- field, y <- field, y^m `mod` q == f x]
      byFibres = q - genericLength units + m * genericLength [x | x <- units, f x^((q-1) `div` m) `mod` q == 1]
      -- A power basis at rank n is embedded by w -> z^l.
      extend old l = [i*l+j | i <- old, j <- [0..l-1]]
      bases = scanl extend [0] steps
      -- z^a z^b = radicand^carry z^index
      law n l = and [((i+j)*l) `divMod` (n*l) == (carry, index*l)
                    | i <- [0..n-1], j <- [0..n-1], let (carry,index) = (i+j) `divMod` n]
      ranks = scanl (*) 1 steps
      possible = [r | r <- [1..m], all (\v -> r*v `mod` m == 0) [e,3]]
      checks = [prime q, all prime steps, (q-1) `mod` m == 0, m*d < q,
                all (\x -> (x*x-c) `mod` q /= 0) field, c `mod` q /= 0,
                all (\l -> any (\v -> v `mod` l /= 0) [e,3]) (nub steps),
                all (\v -> gcd m v > 1) [e,3], possible == [m],
                and (zipWith law ranks steps), and (zipWith (\xs n -> sort xs == [0..n-1]) bases ranks),
                pts == expected, pts == byFibres]
  if and checks then print (q,m,ranks,possible,pts) else error (show checks)
main :: IO ()
main = do
  check 67 2 (-1) [3,2] 97
  check 157 4 5 [2,2,3] 121
