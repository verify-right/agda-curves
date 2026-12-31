{-# OPTIONS --safe --without-K #-}
-- Small parameter checks for `Curves.StepanovParameters.Good` (pure natural-number arithmetic; no field is needed).
-- q = mE + 1 must be a prime power for a field F_q to exist. The values q = 21 and q = 51 are not prime powers,
-- so these checks show the arithmetic of the hypotheses only.
--
-- Hypotheses of `Good m E d M`: 1 ≤ m, 1 ≤ M ≤ E, q ≤ 4M², 2md + 2M + 2 ≤ q.
--
-- Table (computed by exhaustive search over 1 ≤ M ≤ E):
--   q = 21, m = 2, E = 10, d = 3: admissible M = 3.   (The hypotheses hold here.)
--   q = 21, m = 4, 5, 10, d = 3: no admissible M.
--   q = 51, m = 5, E = 10, d = 4: admissible M = 4.   (The hypotheses hold here.)
--   q = 51, m = 5, E = 10, d = 5: no admissible M.
module Curves.StepanovParametersExamples where

open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Nat.Properties using (_≤?_)
open import Relation.Nullary.Decidable using (from-yes)
import Curves.StepanovParameters as P

-- q = 21, m = 2, E = 10, d = 3, M = 3: 1 ≤ 2, 1 ≤ 3 ≤ 10, 21 ≤ 36, 2·2·3 + 2·3 + 2 = 20 ≤ 21.
good-q21-m2-d3 : P.Good 2 10 3 3
good-q21-m2-d3 = record
  { 1≤m = from-yes (1 ≤? 2)
  ; 1≤M = from-yes (1 ≤? 3)
  ; M≤E = from-yes (3 ≤? 10)
  ; q≤4M² = from-yes (21 ≤? 36)
  ; big = from-yes (20 ≤? 21)
  }

-- q = 51, m = 5, E = 10, d = 4, M = 4: 51 ≤ 64, 2·5·4 + 2·4 + 2 = 50 ≤ 51.
good-q51-m5-d4 : P.Good 5 10 4 4
good-q51-m5-d4 = record
  { 1≤m = from-yes (1 ≤? 5)
  ; 1≤M = from-yes (1 ≤? 4)
  ; M≤E = from-yes (4 ≤? 10)
  ; q≤4M² = from-yes (51 ≤? 64)
  ; big = from-yes (50 ≤? 51)
  }
