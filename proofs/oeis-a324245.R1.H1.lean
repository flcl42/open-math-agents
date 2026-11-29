import OMAReductions.R_oeis_a324245_R1

-- Credit: @flcl42
-- The maps are A324245 and A324036 of Vaillant and Delarue.

open OMA.S_oeis_a324245

theorem OMA.solution : OMA.R_oeis_a324245_R1.H1 := by
  intro n k
  let s := fun m : ℕ => if m % 4 = 3 then (3*m+1)/2
    else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4
  change s^[k] (2*n+1) = 2*a^[k] n+1
  have step (x : ℕ) : s (2*x+1) = 2*a x+1 := by
    dsimp [s, a]
    split_ifs <;> omega
  induction k with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply', ih] using step (a^[k] n)
