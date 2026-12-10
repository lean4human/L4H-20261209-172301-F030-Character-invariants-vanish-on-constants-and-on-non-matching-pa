import Target

/-!
Proof of the multiplicative character lemma.

Fix a shift `u` with `v ⬝ᵥ u = 1` under which the function `h` is invariant.
Put `G x = h x` when `v ⬝ᵥ x = 0` and `G x = 1` otherwise. Then every factor
`h x ^ (±1)` of the character invariant equals `G x / G (x + u)`. Translation by
`u` permutes `𝔽₂^m`, so the product is `(∏ G) / (∏ G) = 1`.

For `h = fun _ => c` take `u = e_i` with `v i = 1`. For `h x = g (w ⬝ᵥ x)` with
`w ≠ 0` and `w ≠ v`, take `u = e_k` when `v k = 1` and `w k = 0` for some `k`.
Otherwise the support of `v` lies in the support of `w`; pick `i` with
`v i = w i = 1` and `j` with `v j = 0`, `w j = 1`, and take `u = e_i + e_j`.
-/

open Matrix

theorem charInv_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem charInv_dot_add {m : ℕ} (v x y : Fin m → ZMod 2) :
    v ⬝ᵥ (x + y) = v ⬝ᵥ x + v ⬝ᵥ y := by
  exact dotProduct_add v x y

theorem charInv_dot_single {m : ℕ} (v : Fin m → ZMod 2) (i : Fin m) :
    v ⬝ᵥ Pi.single i (1 : ZMod 2) = v i := by
  rw [dotProduct_single, mul_one]

/-- The character invariant is one whenever `h` is nowhere zero and invariant under a
shift `u` with `v ⬝ᵥ u = 1`. -/
theorem charInv_eq_one_of_shift {m : ℕ} (v : Fin m → ZMod 2)
    (h : (Fin m → ZMod 2) → ℂ) (hh : ∀ x, h x ≠ 0) (u : Fin m → ZMod 2)
    (hvu : v ⬝ᵥ u = 1) (hshift : ∀ x, h (x + u) = h x) : rdCharInv v h = 1 := by
  obtain ⟨G, hG⟩ : ∃ G : (Fin m → ZMod 2) → ℂ,
      G = fun x => if v ⬝ᵥ x = 0 then h x else 1 := ⟨_, rfl⟩
  have hGne : ∀ x, G x ≠ 0 := by
    intro x
    rw [hG]
    dsimp only
    split_ifs
    · exact hh x
    · exact one_ne_zero
  have hF : ∀ x, h x ^ (if v ⬝ᵥ x = 0 then (1 : ℤ) else -1) = G x / G (x + u) := by
    intro x
    have hdx : v ⬝ᵥ (x + u) = v ⬝ᵥ x + 1 := by rw [charInv_dot_add, hvu]
    rw [hG]
    dsimp only
    rcases charInv_zmod2_cases (v ⬝ᵥ x) with h0 | h1
    · have hne : v ⬝ᵥ (x + u) ≠ 0 := by rw [hdx, h0]; decide
      rw [if_pos h0, if_pos h0, if_neg hne, zpow_one, div_one]
    · have hne : v ⬝ᵥ x ≠ 0 := by rw [h1]; decide
      have h2 : v ⬝ᵥ (x + u) = 0 := by rw [hdx, h1]; decide
      rw [if_neg hne, if_neg hne, if_pos h2, hshift, _root_.zpow_neg_one, one_div]
  have hprod : (∏ x : Fin m → ZMod 2, h x ^ (if v ⬝ᵥ x = 0 then (1 : ℤ) else -1)) =
      ∏ x : Fin m → ZMod 2, G x / G (x + u) :=
    Finset.prod_congr rfl (fun x _ => hF x)
  have hre : (∏ x : Fin m → ZMod 2, G (x + u)) = ∏ x : Fin m → ZMod 2, G x :=
    Equiv.prod_comp (Equiv.addRight u) G
  have hne : (∏ x : Fin m → ZMod 2, G x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => hGne x
  unfold rdCharInv
  rw [hprod, Finset.prod_div_distrib, hre]
  exact div_self hne

theorem wishpool_solution : wishpool_target_prop := by
  intro n v hv
  have hv1 : ∃ i, v i = 1 := by
    by_contra hcon
    push Not at hcon
    apply hv
    funext i
    rcases charInv_zmod2_cases (v i) with h | h
    · exact h
    · exact absurd h (hcon i)
  obtain ⟨i, hi⟩ := hv1
  refine ⟨fun c hc => ?_, fun w hw hwv g hg => ?_⟩
  · refine charInv_eq_one_of_shift v (fun _ => c) (fun _ => hc) (Pi.single i 1) ?_ ?_
    · rw [charInv_dot_single, hi]
    · intro x
      rfl
  · have hu : ∃ u : Fin (2 * n) → ZMod 2, v ⬝ᵥ u = 1 ∧ w ⬝ᵥ u = 0 := by
      by_cases hA : ∃ k, v k = 1 ∧ w k = 0
      · obtain ⟨k, hk1, hk2⟩ := hA
        exact ⟨Pi.single k 1, by rw [charInv_dot_single, hk1],
          by rw [charInv_dot_single, hk2]⟩
      · push Not at hA
        have hwi : w i = 1 := (charInv_zmod2_cases (w i)).resolve_left (hA i hi)
        obtain ⟨j, hj⟩ : ∃ j, w j ≠ v j := by
          by_contra hcon
          push Not at hcon
          exact hwv (funext hcon)
        have hvj : v j = 0 := by
          rcases charInv_zmod2_cases (v j) with h | h
          · exact h
          · exfalso
            apply hj
            rw [h]
            exact (charInv_zmod2_cases (w j)).resolve_left (hA j h)
        have hwj : w j = 1 := by
          rcases charInv_zmod2_cases (w j) with h | h
          · exact absurd (h.trans hvj.symm) hj
          · exact h
        refine ⟨Pi.single i 1 + Pi.single j 1, ?_, ?_⟩
        · rw [charInv_dot_add, charInv_dot_single, charInv_dot_single, hi, hvj]
          decide
        · rw [charInv_dot_add, charInv_dot_single, charInv_dot_single, hwi, hwj]
          decide
    obtain ⟨u, hvu, hwu⟩ := hu
    refine charInv_eq_one_of_shift v (fun x => g (w ⬝ᵥ x)) (fun x => hg _) u hvu ?_
    intro x
    show g (w ⬝ᵥ (x + u)) = g (w ⬝ᵥ x)
    rw [charInv_dot_add, hwu, add_zero]
