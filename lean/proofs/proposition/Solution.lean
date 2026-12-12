-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target

/-
Proof from Trureturing at 5f1bb01d92f79c036c93b564d2a7931573620ef4.
The target supplies the original path and operator definitions.
The two supporting proofs below come from WeightedLegalPathTemperleyLieb.lean
and ReferenceFrameTax.lean at the same revision.
-/

set_option autoImplicit false
set_option maxRecDepth 2048

open scoped BigOperators
open Matrix D5.S3.Quantum.Algebra.WeightedLegalPathTemperleyLieb D5.S3.Quantum.Algebra.JonesTemperleyLiebLongMoodyJordanObstruction

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Replace one interior label when its two new incident edges are legal. -/
private noncomputable def replacePath (R : L → L → Prop) (n : ℕ) (s t : L)
    (x : LegalPath R n s t) (i : ℕ) (hi : 0 < i ∧ i < n) (b : L)
    (hleft : R (x.1 ⟨i - 1, by omega⟩) b)
    (hright : R b (x.1 ⟨i + 1, by omega⟩)) : LegalPath R n s t := by
  refine ⟨Function.update x.1 ⟨i, by omega⟩ b, ?_, ?_, ?_⟩
  · have hne : (0 : Fin (n + 1)) ≠ ⟨i, by omega⟩ := by
      apply Fin.ne_of_val_ne
      simp only [Fin.val_zero, Fin.val_mk]
      omega
    simpa [Function.update_of_ne hne] using x.2.1
  · have hne : Fin.last n ≠ ⟨i, by omega⟩ := by
      apply Fin.ne_of_val_ne
      simp only [Fin.val_last, Fin.val_mk]
      omega
    simpa [Function.update_of_ne hne] using x.2.2.1
  · intro k
    by_cases hleftIdx : k.val + 1 = i
    · have hfirst : k.castSucc ≠ (⟨i, by omega⟩ : Fin (n + 1)) := by
        apply Fin.ne_of_val_ne
        simp only [Fin.val_castSucc, Fin.val_mk]
        omega
      have hsecond : k.succ = (⟨i, by omega⟩ : Fin (n + 1)) := by
        apply Fin.ext
        simpa using hleftIdx
      simp only [Function.update_of_ne hfirst, hsecond, Function.update_self]
      have hprev : k.castSucc = (⟨i - 1, by omega⟩ : Fin (n + 1)) := by
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_mk]
        omega
      simpa only [hprev] using hleft
    · by_cases hrightIdx : k.val = i
      · have hfirst : k.castSucc = (⟨i, by omega⟩ : Fin (n + 1)) := by
          apply Fin.ext
          simpa using hrightIdx
        have hsecond : k.succ ≠ (⟨i, by omega⟩ : Fin (n + 1)) := by
          apply Fin.ne_of_val_ne
          simp only [Fin.val_succ, Fin.val_mk]
          omega
        simp only [hfirst, Function.update_self, Function.update_of_ne hsecond]
        have hnext : k.succ = (⟨i + 1, by omega⟩ : Fin (n + 1)) := by
          apply Fin.ext
          simp only [Fin.val_succ, Fin.val_mk]
          omega
        simpa only [hnext] using hright
      · have hfirst : k.castSucc ≠ (⟨i, by omega⟩ : Fin (n + 1)) := by
          apply Fin.ne_of_val_ne
          simp only [Fin.val_castSucc, Fin.val_mk]
          omega
        have hsecond : k.succ ≠ (⟨i, by omega⟩ : Fin (n + 1)) := by
          apply Fin.ne_of_val_ne
          simp only [Fin.val_succ, Fin.val_mk]
          omega
        simpa only [Function.update_of_ne hfirst, Function.update_of_ne hsecond]
          using x.2.2.2 k

/-- A local path fiber is exactly the set of neighbors of its common flank. -/
private noncomputable def fiberEquiv (R : L → L → Prop) (hR : Std.Symm R)
    (n : ℕ) (s t : L) (x : LegalPath R n s t)
    (i : ℕ) (hi : 0 < i ∧ i < n)
    (hflank : x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩) :
    {z : LegalPath R n s t //
        ∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k} ≃
      {b : L // R (x.1 ⟨i - 1, by omega⟩) b} := by
  let mid : Fin (n + 1) := ⟨i, by omega⟩
  let prev : Fin (n + 1) := ⟨i - 1, by omega⟩
  let edge : Fin n := ⟨i - 1, by omega⟩
  have hedgePrev : edge.castSucc = prev := by
    apply Fin.ext
    simp [edge, prev]
  have hedgeMid : edge.succ = mid := by
    apply Fin.ext
    simp [edge, mid]
    omega
  refine {
    toFun := fun z => ⟨z.1.1 mid, ?_⟩
    invFun := fun b => ⟨replacePath R n s t x i hi b.1 b.2 ?_, ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · have hpath := z.1.2.2.2 edge
    rw [hedgePrev, hedgeMid] at hpath
    simpa only [prev] using (z.2 prev (by simp [prev]; omega)) ▸ hpath
  · exact hflank ▸ hR.symm _ _ b.2
  · intro k hk
    have hne : k ≠ mid := by
      apply Fin.ne_of_val_ne
      simpa only [mid] using hk
    change Function.update x.1 mid b.1 k = x.1 k
    exact Function.update_of_ne hne b.1 x.1
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    funext k
    by_cases hk : k = mid
    · subst k
      simp [replacePath, mid]
    · have hv : k.val ≠ i := by
        simpa only [mid] using Fin.val_ne_of_ne hk
      change Function.update x.1 mid (z.1.1 mid) k = z.1.1 k
      rw [Function.update_of_ne hk]
      exact (z.2 k hv).symm
  · intro b
    apply Subtype.ext
    simp [replacePath, mid]

/-- FT.13 for all fixed-endpoint legal path spaces, including empty ones. -/
private theorem weighted_legal_path_temperley_lieb
    (R : L → L → Prop) [DecidableRel R] (hR : Std.Symm R)
    (d : L → ℝ) (hd : ∀ a, 0 < d a)
    (δ : ℝ) (hδ : 0 < δ)
    (hPF : ∀ a, (∑ b : L with R a b, d b) = δ * d a)
    (n : ℕ) (s t : L) :
    (∀ (i : ℕ) (hi : 0 < i ∧ i < n),
      (pathProjection R d δ n s t i hi).conjTranspose =
        pathProjection R d δ n s t i hi ∧
      pathProjection R d δ n s t i hi * pathProjection R d δ n s t i hi =
        pathProjection R d δ n s t i hi) ∧
    (∀ (i : ℕ) (hi : 0 < i ∧ i + 1 < n),
      pathProjection R d δ n s t i ⟨hi.1, by omega⟩ *
          pathProjection R d δ n s t (i + 1) ⟨by omega, hi.2⟩ *
          pathProjection R d δ n s t i ⟨hi.1, by omega⟩ =
        ((δ⁻¹ : ℂ) ^ 2) •
          pathProjection R d δ n s t i ⟨hi.1, by omega⟩) ∧
    (∀ (i j : ℕ) (hi : 0 < i ∧ i < n) (hj : 0 < j ∧ j < n),
      i + 2 ≤ j ∨ j + 2 ≤ i →
      pathProjection R d δ n s t i hi * pathProjection R d δ n s t j hj =
        pathProjection R d δ n s t j hj * pathProjection R d δ n s t i hi) := by
  have local_ext (i : ℕ) (hi : 0 < i ∧ i < n)
      (x y : LegalPath R n s t)
      (haway : ∀ k : Fin (n + 1), k.val ≠ i → x.1 k = y.1 k)
      (hcenter : x.1 ⟨i, by omega⟩ = y.1 ⟨i, by omega⟩) : x = y := by
    apply Subtype.ext
    funext k
    by_cases hk : k.val = i
    · have hk' : k = (⟨i, by omega⟩ : Fin (n + 1)) := Fin.ext hk
      simpa only [hk'] using hcenter
    · exact haway k hk
  have edge_left (x : LegalPath R n s t) (i : ℕ) (hi : 0 < i ∧ i < n) :
      R (x.1 ⟨i - 1, by omega⟩) (x.1 ⟨i, by omega⟩) := by
    let k : Fin n := ⟨i - 1, by omega⟩
    have hfirst : k.castSucc = (⟨i - 1, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp [k]
    have hsecond : k.succ = (⟨i, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp [k]
      omega
    simpa only [hfirst, hsecond] using x.2.2.2 k
  have edge_right (x : LegalPath R n s t) (i : ℕ) (hi : 0 < i ∧ i < n) :
      R (x.1 ⟨i, by omega⟩) (x.1 ⟨i + 1, by omega⟩) := by
    let k : Fin n := ⟨i, by omega⟩
    have hfirst : k.castSucc = (⟨i, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp [k]
    have hsecond : k.succ = (⟨i + 1, by omega⟩ : Fin (n + 1)) := by
      apply Fin.ext
      simp [k]
    simpa only [hfirst, hsecond] using x.2.2.2 k
  have fiber_weight_sum (i : ℕ) (hi : 0 < i ∧ i < n)
      (x : LegalPath R n s t)
      (hflank : x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩) :
      (∑ z : LegalPath R n s t,
        if ∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k then
          d (z.1 ⟨i, by omega⟩) else 0) =
        δ * d (x.1 ⟨i - 1, by omega⟩) := by
    classical
    let e := fiberEquiv R hR n s t x i hi hflank
    calc
      _ = ∑ z ∈ (Finset.univ.filter fun z : LegalPath R n s t =>
            ∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k),
            d (z.1 ⟨i, by omega⟩) := by
        simp only [Finset.sum_filter]
      _ = ∑ z : {z : LegalPath R n s t //
            ∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k},
            d (z.1.1 ⟨i, by omega⟩) :=
        Finset.sum_subtype _ (by simp) _
      _ = ∑ b : {b : L // R (x.1 ⟨i - 1, by omega⟩) b}, d b.1 := by
        apply Fintype.sum_equiv e
        intro z
        rfl
      _ = ∑ b : L with R (x.1 ⟨i - 1, by omega⟩) b, d b := by
        exact (Finset.sum_subtype _ (by simp) d).symm
      _ = _ := hPF _
  have fiber_normalized_sum (i : ℕ) (hi : 0 < i ∧ i < n)
      (x : LegalPath R n s t)
      (hflank : x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩) :
      (∑ z : LegalPath R n s t,
        if ∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k then
          ((d (z.1 ⟨i, by omega⟩) /
            (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) else 0) = 1 := by
    classical
    have hden : δ * d (x.1 ⟨i - 1, by omega⟩) ≠ 0 :=
      mul_ne_zero (ne_of_gt hδ) (ne_of_gt (hd _))
    have hsum := fiber_weight_sum i hi x hflank
    calc
      _ = (((∑ z : LegalPath R n s t,
            if ∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k then
              d (z.1 ⟨i, by omega⟩) else 0) /
          (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) := by
        rw [Finset.sum_div]
        push_cast
        apply Finset.sum_congr rfl
        intro z _
        split_ifs <;> simp
      _ = 1 := by rw [hsum]; simp [hden]
  have coeff_identity (a b c w : L) :
      ((Real.sqrt (d a * d c) / (δ * d w) : ℝ) : ℂ) *
          ((Real.sqrt (d c * d b) / (δ * d w) : ℝ) : ℂ) =
        ((Real.sqrt (d a * d b) / (δ * d w) : ℝ) : ℂ) *
          ((d c / (δ * d w) : ℝ) : ℂ) := by
    have hsqrt : Real.sqrt (d a * d c) * Real.sqrt (d c * d b) =
        Real.sqrt (d a * d b) * d c := by
      rw [Real.sqrt_mul (le_of_lt (hd a)), Real.sqrt_mul (le_of_lt (hd c)),
        Real.sqrt_mul (le_of_lt (hd a))]
      calc
        _ = Real.sqrt (d a) * Real.sqrt (d b) *
              (Real.sqrt (d c) ^ 2) := by ring
        _ = _ := by rw [Real.sq_sqrt (le_of_lt (hd c))]
    have hreal :
        Real.sqrt (d a * d c) / (δ * d w) *
            (Real.sqrt (d c * d b) / (δ * d w)) =
          Real.sqrt (d a * d b) / (δ * d w) *
            (d c / (δ * d w)) := by
      calc
        _ = (Real.sqrt (d a * d c) * Real.sqrt (d c * d b)) /
              ((δ * d w) ^ 2) := by ring
        _ = (Real.sqrt (d a * d b) * d c) / ((δ * d w) ^ 2) := by
          rw [hsqrt]
        _ = _ := by ring
    exact_mod_cast hreal
  have adjacent_first_survivor (i : ℕ) (hi : 0 < i ∧ i + 1 < n)
      (x : LegalPath R n s t)
      (hflank : x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩) :
      ∃ z : LegalPath R n s t,
        (∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k) ∧
        z.1 ⟨i, by omega⟩ = x.1 ⟨i + 2, by omega⟩ ∧
        ∀ v u : LegalPath R n s t,
          pathProjection R d δ n s t i ⟨hi.1, by omega⟩ x v *
              pathProjection R d δ n s t (i + 1) ⟨by omega, hi.2⟩ v u ≠ 0 →
            v = z := by
    have hedge : R (x.1 ⟨i + 1, by omega⟩)
        (x.1 ⟨i + 2, by omega⟩) := by
      let k : Fin n := ⟨i + 1, by omega⟩
      have hfirst : k.castSucc = (⟨i + 1, by omega⟩ : Fin (n + 1)) := by
        apply Fin.ext
        simp [k]
      have hsecond : k.succ = (⟨i + 2, by omega⟩ : Fin (n + 1)) := by
        apply Fin.ext
        simp [k]
      simpa only [hfirst, hsecond] using x.2.2.2 k
    have hleft : R (x.1 ⟨i - 1, by omega⟩)
        (x.1 ⟨i + 2, by omega⟩) := by
      rw [hflank]
      exact hedge
    have hright : R (x.1 ⟨i + 2, by omega⟩)
        (x.1 ⟨i + 1, by omega⟩) := hR.symm _ _ hedge
    let z : LegalPath R n s t :=
      replacePath R n s t x i ⟨hi.1, by omega⟩
        (x.1 ⟨i + 2, by omega⟩) hleft hright
    have hzaway : ∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k := by
      intro k hk
      have hne : k ≠ (⟨i, by omega⟩ : Fin (n + 1)) :=
        Fin.ne_of_val_ne (by simpa only [Fin.val_mk] using hk)
      change Function.update x.1 ⟨i, by omega⟩
        (x.1 ⟨i + 2, by omega⟩) k = x.1 k
      exact Function.update_of_ne hne _ _
    have hzcenter : z.1 ⟨i, by omega⟩ = x.1 ⟨i + 2, by omega⟩ := by
      change Function.update x.1 ⟨i, by omega⟩
        (x.1 ⟨i + 2, by omega⟩) ⟨i, by omega⟩ = _
      exact Function.update_self _ _ _
    refine ⟨z, hzaway, hzcenter, ?_⟩
    intro v u hnon
    have hfirst : pathProjection R d δ n s t i ⟨hi.1, by omega⟩ x v ≠ 0 := by
      intro he
      exact hnon (by rw [he, zero_mul])
    have hsecond : pathProjection R d δ n s t (i + 1)
        ⟨by omega, hi.2⟩ v u ≠ 0 := by
      intro he
      exact hnon (by rw [he, mul_zero])
    have hsi : (∀ k : Fin (n + 1), k.val ≠ i → x.1 k = v.1 k) ∧
        x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩ := by
      by_contra hn
      apply hfirst
      unfold pathProjection
      rw [if_neg hn]
    have hsj : (∀ k : Fin (n + 1), k.val ≠ i + 1 → v.1 k = u.1 k) ∧
        v.1 ⟨i + 1 - 1, by omega⟩ = v.1 ⟨i + 1 + 1, by omega⟩ := by
      by_contra hn
      apply hsecond
      unfold pathProjection
      rw [if_neg hn]
    have hvcenter : v.1 ⟨i, by omega⟩ = z.1 ⟨i, by omega⟩ := by
      calc
        _ = v.1 ⟨i + 2, by omega⟩ := by simpa only [Nat.add_sub_cancel_right] using hsj.2
        _ = x.1 ⟨i + 2, by omega⟩ :=
          (hsi.1 ⟨i + 2, by omega⟩ (by simp only [Fin.val_mk]; omega)).symm
        _ = _ := hzcenter.symm
    have haway_vz : ∀ k : Fin (n + 1), k.val ≠ i → v.1 k = z.1 k := by
      intro k hk
      exact (hsi.1 k hk).symm.trans (hzaway k hk).symm
    exact local_ext i ⟨hi.1, by omega⟩ v z haway_vz hvcenter
  have adjacent_second_survivor (i : ℕ) (hi : 0 < i ∧ i + 1 < n)
      (x z : LegalPath R n s t)
      (hflank : x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩)
      (hzaway : ∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k)
      (y u : LegalPath R n s t)
      (hnon : pathProjection R d δ n s t (i + 1) ⟨by omega, hi.2⟩ z u *
          pathProjection R d δ n s t i ⟨hi.1, by omega⟩ u y ≠ 0) : u = z := by
    have hfirst : pathProjection R d δ n s t (i + 1)
        ⟨by omega, hi.2⟩ z u ≠ 0 := by
      intro he
      exact hnon (by rw [he, zero_mul])
    have hsecond : pathProjection R d δ n s t i
        ⟨hi.1, by omega⟩ u y ≠ 0 := by
      intro he
      exact hnon (by rw [he, mul_zero])
    have hzu : (∀ k : Fin (n + 1), k.val ≠ i + 1 → z.1 k = u.1 k) ∧
        z.1 ⟨i + 1 - 1, by omega⟩ = z.1 ⟨i + 1 + 1, by omega⟩ := by
      by_contra hn
      apply hfirst
      unfold pathProjection
      rw [if_neg hn]
    have huy : (∀ k : Fin (n + 1), k.val ≠ i → u.1 k = y.1 k) ∧
        u.1 ⟨i - 1, by omega⟩ = u.1 ⟨i + 1, by omega⟩ := by
      by_contra hn
      apply hsecond
      unfold pathProjection
      rw [if_neg hn]
    have hcenter : u.1 ⟨i + 1, by omega⟩ = z.1 ⟨i + 1, by omega⟩ := by
      calc
        _ = u.1 ⟨i - 1, by omega⟩ := huy.2.symm
        _ = z.1 ⟨i - 1, by omega⟩ :=
          (hzu.1 ⟨i - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)).symm
        _ = x.1 ⟨i - 1, by omega⟩ :=
          hzaway ⟨i - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
        _ = x.1 ⟨i + 1, by omega⟩ := hflank
        _ = _ := (hzaway ⟨i + 1, by omega⟩
          (by simp only [Fin.val_mk]; omega)).symm
    have haway : ∀ k : Fin (n + 1), k.val ≠ i + 1 → u.1 k = z.1 k := by
      intro k hk
      exact (hzu.1 k hk).symm
    exact local_ext (i + 1) ⟨by omega, hi.2⟩ u z haway hcenter
  constructor
  · intro i hi
    constructor
    · ext x y
      have hxy :
          ((∀ k : Fin (n + 1), k.val ≠ i → x.1 k = y.1 k) ∧
              x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩) ↔
            ((∀ k : Fin (n + 1), k.val ≠ i → y.1 k = x.1 k) ∧
              y.1 ⟨i - 1, by omega⟩ = y.1 ⟨i + 1, by omega⟩) := by
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨fun k hk => (ha k hk).symm, ?_⟩
          rw [← ha ⟨i - 1, by omega⟩ (by simp only [Fin.val_mk]; omega),
            ← ha ⟨i + 1, by omega⟩ (by simp only [Fin.val_mk]; omega)]
          exact hb
        · rintro ⟨ha, hb⟩
          refine ⟨fun k hk => (ha k hk).symm, ?_⟩
          rw [← ha ⟨i - 1, by omega⟩ (by simp only [Fin.val_mk]; omega),
            ← ha ⟨i + 1, by omega⟩ (by simp only [Fin.val_mk]; omega)]
          exact hb
      by_cases h : (∀ k : Fin (n + 1), k.val ≠ i → x.1 k = y.1 k) ∧
          x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩
      · have h' := hxy.mp h
        have hflank := h.1 ⟨i - 1, by omega⟩
          (by simp only [Fin.val_mk]; omega)
        change star (pathProjection R d δ n s t i hi y x) =
          pathProjection R d δ n s t i hi x y
        unfold pathProjection
        rw [if_pos h', if_pos h]
        rw [Complex.star_def, Complex.conj_ofReal]
        rw [hflank]
        congr 1
        ring
      · have h' : ¬ ((∀ k : Fin (n + 1), k.val ≠ i → y.1 k = x.1 k) ∧
            y.1 ⟨i - 1, by omega⟩ = y.1 ⟨i + 1, by omega⟩) := by
          exact fun hh => h (hxy.mpr hh)
        change star (pathProjection R d δ n s t i hi y x) =
          pathProjection R d δ n s t i hi x y
        unfold pathProjection
        rw [if_neg h', if_neg h, star_zero]
    · ext x y
      change (pathProjection R d δ n s t i hi *
        pathProjection R d δ n s t i hi) x y =
          pathProjection R d δ n s t i hi x y
      rw [Matrix.mul_apply]
      by_cases hxy :
          (∀ k : Fin (n + 1), k.val ≠ i → x.1 k = y.1 k) ∧
            x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩
      · have hnorm :
            (∑ z : LegalPath R n s t,
              if ∀ k : Fin (n + 1), k.val ≠ i → x.1 k = z.1 k then
                ((d (z.1 ⟨i, by omega⟩) /
                  (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) else 0) = 1 := by
          convert fiber_normalized_sum i hi x hxy.2 using 1
          apply Finset.sum_congr rfl
          intro z _
          have heq :
              (∀ k : Fin (n + 1), k.val ≠ i → x.1 k = z.1 k) ↔
                (∀ k : Fin (n + 1), k.val ≠ i → z.1 k = x.1 k) := by
            constructor <;> intro h k hk <;> exact (h k hk).symm
          simp only [heq]
        have hterm (z : LegalPath R n s t) :
            pathProjection R d δ n s t i hi x z *
                pathProjection R d δ n s t i hi z y =
              if ∀ k : Fin (n + 1), k.val ≠ i → x.1 k = z.1 k then
                ((Real.sqrt (d (x.1 ⟨i, by omega⟩) *
                    d (y.1 ⟨i, by omega⟩)) /
                  (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) *
                  ((d (z.1 ⟨i, by omega⟩) /
                    (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ)
              else 0 := by
          by_cases hxz : ∀ k : Fin (n + 1), k.val ≠ i → x.1 k = z.1 k
          · have hzx :
                (∀ k : Fin (n + 1), k.val ≠ i → z.1 k = y.1 k) ∧
                  z.1 ⟨i - 1, by omega⟩ = z.1 ⟨i + 1, by omega⟩ := by
              constructor
              · intro k hk
                exact (hxz k hk).symm.trans (hxy.1 k hk)
              · rw [← hxz ⟨i - 1, by omega⟩
                  (by simp only [Fin.val_mk]; omega),
                  ← hxz ⟨i + 1, by omega⟩
                    (by simp only [Fin.val_mk]; omega)]
                exact hxy.2
            have hprev := hxz ⟨i - 1, by omega⟩
              (by simp only [Fin.val_mk]; omega)
            unfold pathProjection
            rw [if_pos ⟨hxz, hxy.2⟩, if_pos hzx, if_pos hxz]
            rw [← hprev]
            exact coeff_identity _ _ _ _
          · have hnsupport : ¬ ((∀ k : Fin (n + 1), k.val ≠ i →
                x.1 k = z.1 k) ∧
                x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩) :=
              fun hz => hxz hz.1
            unfold pathProjection
            rw [if_neg hnsupport, zero_mul, if_neg hxz]
        calc
          (∑ z : LegalPath R n s t,
              pathProjection R d δ n s t i hi x z *
                pathProjection R d δ n s t i hi z y) =
              ∑ z : LegalPath R n s t,
                if ∀ k : Fin (n + 1), k.val ≠ i → x.1 k = z.1 k then
                  ((Real.sqrt (d (x.1 ⟨i, by omega⟩) *
                    d (y.1 ⟨i, by omega⟩)) /
                    (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) *
                    ((d (z.1 ⟨i, by omega⟩) /
                      (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ)
                else 0 := by simp only [hterm]
          _ = ((Real.sqrt (d (x.1 ⟨i, by omega⟩) *
                d (y.1 ⟨i, by omega⟩)) /
                (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) := by
              calc
                _ = ((Real.sqrt (d (x.1 ⟨i, by omega⟩) *
                      d (y.1 ⟨i, by omega⟩)) /
                      (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) *
                    (∑ z : LegalPath R n s t,
                      if ∀ k : Fin (n + 1), k.val ≠ i → x.1 k = z.1 k then
                        ((d (z.1 ⟨i, by omega⟩) /
                          (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) else 0) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro z _
                    split_ifs <;> simp
                _ = _ := by rw [hnorm, mul_one]
          _ = pathProjection R d δ n s t i hi x y := by
              unfold pathProjection
              rw [if_pos hxy]
      · have hterm (z : LegalPath R n s t) :
            pathProjection R d δ n s t i hi x z *
                pathProjection R d δ n s t i hi z y = 0 := by
          by_cases hxz :
              (∀ k : Fin (n + 1), k.val ≠ i → x.1 k = z.1 k) ∧
                x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩
          · have hnzy : ¬ ((∀ k : Fin (n + 1), k.val ≠ i →
                z.1 k = y.1 k) ∧
                z.1 ⟨i - 1, by omega⟩ = z.1 ⟨i + 1, by omega⟩) := by
              intro hzy
              apply hxy
              refine ⟨?_, hxz.2⟩
              intro k hk
              exact (hxz.1 k hk).trans (hzy.1 k hk)
            unfold pathProjection
            rw [if_pos hxz, if_neg hnzy, mul_zero]
          · unfold pathProjection
            rw [if_neg hxz, zero_mul]
        simp only [hterm, Finset.sum_const_zero]
        unfold pathProjection
        rw [if_neg hxy]
  constructor
  · intro i hi
    let Pi := pathProjection R d δ n s t i ⟨hi.1, by omega⟩
    let Pj := pathProjection R d δ n s t (i + 1) ⟨by omega, hi.2⟩
    ext x y
    change ((Pi * Pj) * Pi) x y = (((δ⁻¹ : ℂ) ^ 2) • Pi) x y
    rw [Matrix.smul_apply, smul_eq_mul]
    by_cases hflank : x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩
    · obtain ⟨z, hzaway, hzcenter, hfirst⟩ :=
        adjacent_first_survivor i hi x hflank
      have hinner (u : LegalPath R n s t) :
          (Pi * Pj) x u = Pi x z * Pj z u := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_single z
        · intro v _ hvz
          have hzero : Pi x v * Pj v u = 0 := by
            by_contra hnon
            exact hvz (hfirst v u hnon)
          exact hzero
        · intro hznot
          exact (hznot (Finset.mem_univ z)).elim
      have houter : ((Pi * Pj) * Pi) x y =
          (Pi x z * Pj z z) * Pi z y := by
        rw [Matrix.mul_apply]
        simp_rw [hinner]
        apply Finset.sum_eq_single z
        · intro u _ huz
          have hzero : Pj z u * Pi u y = 0 := by
            by_contra hnon
            exact huz (adjacent_second_survivor i hi x z hflank hzaway y u hnon)
          calc
            (Pi x z * Pj z u) * Pi u y = Pi x z * (Pj z u * Pi u y) := by ring
            _ = 0 := by rw [hzero, mul_zero]
        · intro hznot
          exact (hznot (Finset.mem_univ z)).elim
      rw [houter]
      have hzflank : z.1 ⟨i - 1, by omega⟩ = z.1 ⟨i + 1, by omega⟩ := by
        calc
          _ = x.1 ⟨i - 1, by omega⟩ :=
            hzaway _ (by simp only [Fin.val_mk]; omega)
          _ = x.1 ⟨i + 1, by omega⟩ := hflank
          _ = _ := (hzaway _ (by simp only [Fin.val_mk]; omega)).symm
      have hsupport :
          ((∀ k : Fin (n + 1), k.val ≠ i → z.1 k = y.1 k) ∧
              z.1 ⟨i - 1, by omega⟩ = z.1 ⟨i + 1, by omega⟩) ↔
            ((∀ k : Fin (n + 1), k.val ≠ i → x.1 k = y.1 k) ∧
              x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩) := by
        constructor
        · intro hz
          refine ⟨?_, hflank⟩
          intro k hk
          exact (hzaway k hk).symm.trans (hz.1 k hk)
        · intro hx
          refine ⟨?_, hzflank⟩
          intro k hk
          exact (hzaway k hk).trans (hx.1 k hk)
      by_cases hxy : (∀ k : Fin (n + 1), k.val ≠ i → x.1 k = y.1 k) ∧
          x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩
      · have hxz : (∀ k : Fin (n + 1), k.val ≠ i → x.1 k = z.1 k) ∧
            x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩ :=
          ⟨fun k hk => (hzaway k hk).symm, hflank⟩
        have hzy := hsupport.mpr hxy
        have hdiag :
            (∀ k : Fin (n + 1), k.val ≠ i + 1 → z.1 k = z.1 k) ∧
              z.1 ⟨i + 1 - 1, by omega⟩ = z.1 ⟨i + 1 + 1, by omega⟩ := by
          refine ⟨fun _ _ => rfl, ?_⟩
          have hlast := hzaway ⟨i + 2, by omega⟩
            (by simp only [Fin.val_mk]; omega)
          simpa only [Nat.add_sub_cancel_right] using hzcenter.trans hlast.symm
        have hPixz : Pi x z =
            ((Real.sqrt (d (x.1 ⟨i, by omega⟩) *
                d (x.1 ⟨i + 2, by omega⟩)) /
              (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) := by
          unfold Pi pathProjection
          rw [if_pos hxz, hzcenter]
        have hPizy : Pi z y =
            ((Real.sqrt (d (x.1 ⟨i + 2, by omega⟩) *
                d (y.1 ⟨i, by omega⟩)) /
              (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) := by
          unfold Pi pathProjection
          rw [if_pos hzy, hzcenter,
            hzaway ⟨i - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)]
        have hPixy : Pi x y =
            ((Real.sqrt (d (x.1 ⟨i, by omega⟩) *
                d (y.1 ⟨i, by omega⟩)) /
              (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) := by
          unfold Pi pathProjection
          rw [if_pos hxy]
        have hmid : z.1 ⟨i + 1, by omega⟩ = x.1 ⟨i - 1, by omega⟩ := by
          calc
            _ = x.1 ⟨i + 1, by omega⟩ :=
              hzaway _ (by simp only [Fin.val_mk]; omega)
            _ = _ := hflank.symm
        have hPjzz : Pj z z =
            ((d (x.1 ⟨i - 1, by omega⟩) /
              (δ * d (x.1 ⟨i + 2, by omega⟩)) : ℝ) : ℂ) := by
          unfold Pj pathProjection
          rw [if_pos hdiag, hmid]
          have hden : z.1 ⟨i + 1 - 1, by omega⟩ =
              x.1 ⟨i + 2, by omega⟩ := by
            simpa only [Nat.add_sub_cancel_right] using hzcenter
          rw [hden, Real.sqrt_mul_self (le_of_lt (hd _))]
        have hpair : Pi x z * Pi z y =
            Pi x y *
              ((d (x.1 ⟨i + 2, by omega⟩) /
                (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) := by
          rw [hPixz, hPizy, hPixy]
          exact coeff_identity _ _ _ _
        have hscalar :
            ((d (x.1 ⟨i + 2, by omega⟩) /
              (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ) *
              ((d (x.1 ⟨i - 1, by omega⟩) /
                (δ * d (x.1 ⟨i + 2, by omega⟩)) : ℝ) : ℂ) =
              (δ⁻¹ : ℂ) ^ 2 := by
          have hδne : δ ≠ 0 := ne_of_gt hδ
          have ha : d (x.1 ⟨i - 1, by omega⟩) ≠ 0 := ne_of_gt (hd _)
          have hb : d (x.1 ⟨i + 2, by omega⟩) ≠ 0 := ne_of_gt (hd _)
          have hreal :
              d (x.1 ⟨i + 2, by omega⟩) /
                  (δ * d (x.1 ⟨i - 1, by omega⟩)) *
                (d (x.1 ⟨i - 1, by omega⟩) /
                  (δ * d (x.1 ⟨i + 2, by omega⟩))) =
                (δ⁻¹ : ℝ) ^ 2 := by
            field_simp
          exact_mod_cast hreal
        calc
          (Pi x z * Pj z z) * Pi z y = (Pi x z * Pi z y) * Pj z z := by ring
          _ = (Pi x y *
              ((d (x.1 ⟨i + 2, by omega⟩) /
                (δ * d (x.1 ⟨i - 1, by omega⟩)) : ℝ) : ℂ)) * Pj z z := by
            rw [hpair]
          _ = Pi x y * (δ⁻¹ : ℂ) ^ 2 := by
            rw [hPjzz, mul_assoc, hscalar]
          _ = (δ⁻¹ : ℂ) ^ 2 * Pi x y := by ring
      · have hzy : ¬ ((∀ k : Fin (n + 1), k.val ≠ i → z.1 k = y.1 k) ∧
            z.1 ⟨i - 1, by omega⟩ = z.1 ⟨i + 1, by omega⟩) := by
          exact fun hz => hxy (hsupport.mp hz)
        have hzeroZ : Pi z y = 0 := by
          unfold Pi pathProjection
          rw [if_neg hzy]
        have hzeroX : Pi x y = 0 := by
          unfold Pi pathProjection
          rw [if_neg hxy]
        rw [hzeroZ, hzeroX, mul_zero, mul_zero]
    · have hzero (v : LegalPath R n s t) : Pi x v = 0 := by
        unfold Pi pathProjection
        rw [if_neg (fun h => hflank h.2)]
      have hleft : ((Pi * Pj) * Pi) x y = 0 := by
        simp [Matrix.mul_apply, hzero]
      have hright : Pi x y = 0 := hzero y
      rw [hleft, hright, mul_zero]
  · have ordered (i j : ℕ) (hi : 0 < i ∧ i < n) (hj : 0 < j ∧ j < n)
        (hij : i + 2 ≤ j) :
        pathProjection R d δ n s t i hi * pathProjection R d δ n s t j hj =
          pathProjection R d δ n s t j hj * pathProjection R d δ n s t i hi := by
      let Pi := pathProjection R d δ n s t i hi
      let Pj := pathProjection R d δ n s t j hj
      have support (k : ℕ) (hk : 0 < k ∧ k < n)
          (u v : LegalPath R n s t)
          (hnon : pathProjection R d δ n s t k hk u v ≠ 0) :
          (∀ r : Fin (n + 1), r.val ≠ k → u.1 r = v.1 r) ∧
            u.1 ⟨k - 1, by omega⟩ = u.1 ⟨k + 1, by omega⟩ := by
        by_contra hn
        apply hnon
        unfold pathProjection
        rw [if_neg hn]
      ext x y
      rw [Matrix.mul_apply, Matrix.mul_apply]
      let H : Prop :=
        (∀ k : Fin (n + 1), k.val ≠ i → k.val ≠ j → x.1 k = y.1 k) ∧
          x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩ ∧
          x.1 ⟨j - 1, by omega⟩ = x.1 ⟨j + 1, by omega⟩
      have forward (z : LegalPath R n s t) (hnon : Pi x z * Pj z y ≠ 0) : H := by
        have hix : Pi x z ≠ 0 := by
          intro he
          exact hnon (by rw [he, zero_mul])
        have hjz : Pj z y ≠ 0 := by
          intro he
          exact hnon (by rw [he, mul_zero])
        have hsi := support i hi x z hix
        have hsj := support j hj z y hjz
        refine ⟨?_, hsi.2, ?_⟩
        · intro k hki hkj
          exact (hsi.1 k hki).trans (hsj.1 k hkj)
        · calc
            x.1 ⟨j - 1, by omega⟩ = z.1 ⟨j - 1, by omega⟩ :=
              hsi.1 _ (by simp only [Fin.val_mk]; omega)
            _ = z.1 ⟨j + 1, by omega⟩ := hsj.2
            _ = x.1 ⟨j + 1, by omega⟩ :=
              (hsi.1 _ (by simp only [Fin.val_mk]; omega)).symm
      have reverse (z : LegalPath R n s t) (hnon : Pj x z * Pi z y ≠ 0) : H := by
        have hjx : Pj x z ≠ 0 := by
          intro he
          exact hnon (by rw [he, zero_mul])
        have hiz : Pi z y ≠ 0 := by
          intro he
          exact hnon (by rw [he, mul_zero])
        have hsj := support j hj x z hjx
        have hsi := support i hi z y hiz
        refine ⟨?_, ?_, hsj.2⟩
        · intro k hki hkj
          exact (hsj.1 k hkj).trans (hsi.1 k hki)
        · calc
            x.1 ⟨i - 1, by omega⟩ = z.1 ⟨i - 1, by omega⟩ :=
              hsj.1 _ (by simp only [Fin.val_mk]; omega)
            _ = z.1 ⟨i + 1, by omega⟩ := hsi.2
            _ = x.1 ⟨i + 1, by omega⟩ :=
              (hsj.1 _ (by simp only [Fin.val_mk]; omega)).symm
      by_cases hH : H
      · have make (k : ℕ) (hk : 0 < k ∧ k < n)
            (hprev : x.1 ⟨k - 1, by omega⟩ = y.1 ⟨k - 1, by omega⟩)
            (hnext : x.1 ⟨k + 1, by omega⟩ = y.1 ⟨k + 1, by omega⟩) :
            ∃ z : LegalPath R n s t,
              (∀ r : Fin (n + 1), r.val ≠ k → z.1 r = x.1 r) ∧
                z.1 ⟨k, by omega⟩ = y.1 ⟨k, by omega⟩ := by
          have hleft : R (x.1 ⟨k - 1, by omega⟩) (y.1 ⟨k, by omega⟩) := by
            rw [hprev]
            exact edge_left y k hk
          have hright : R (y.1 ⟨k, by omega⟩) (x.1 ⟨k + 1, by omega⟩) := by
            rw [hnext]
            exact edge_right y k hk
          let z := replacePath R n s t x k hk (y.1 ⟨k, by omega⟩) hleft hright
          refine ⟨z, ?_, ?_⟩
          · intro r hr
            have hne : r ≠ (⟨k, by omega⟩ : Fin (n + 1)) :=
              Fin.ne_of_val_ne (by simpa only [Fin.val_mk] using hr)
            change Function.update x.1 ⟨k, by omega⟩
              (y.1 ⟨k, by omega⟩) r = x.1 r
            exact Function.update_of_ne hne _ _
          · change Function.update x.1 ⟨k, by omega⟩
              (y.1 ⟨k, by omega⟩) ⟨k, by omega⟩ = _
            exact Function.update_self _ _ _
        have hprevI : x.1 ⟨i - 1, by omega⟩ = y.1 ⟨i - 1, by omega⟩ :=
          hH.1 _ (by simp only [Fin.val_mk]; omega)
            (by simp only [Fin.val_mk]; omega)
        have hnextI : x.1 ⟨i + 1, by omega⟩ = y.1 ⟨i + 1, by omega⟩ :=
          hH.1 _ (by simp only [Fin.val_mk]; omega)
            (by simp only [Fin.val_mk]; omega)
        have hprevJ : x.1 ⟨j - 1, by omega⟩ = y.1 ⟨j - 1, by omega⟩ :=
          hH.1 _ (by simp only [Fin.val_mk]; omega)
            (by simp only [Fin.val_mk]; omega)
        have hnextJ : x.1 ⟨j + 1, by omega⟩ = y.1 ⟨j + 1, by omega⟩ :=
          hH.1 _ (by simp only [Fin.val_mk]; omega)
            (by simp only [Fin.val_mk]; omega)
        obtain ⟨zi, hziaway, hzicenter⟩ := make i hi hprevI hnextI
        obtain ⟨zj, hzjaway, hzjcenter⟩ := make j hj hprevJ hnextJ
        have hxi : (∀ r : Fin (n + 1), r.val ≠ i → x.1 r = zi.1 r) ∧
            x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩ :=
          ⟨fun r hr => (hziaway r hr).symm, hH.2.1⟩
        have hxj : (∀ r : Fin (n + 1), r.val ≠ j → x.1 r = zj.1 r) ∧
            x.1 ⟨j - 1, by omega⟩ = x.1 ⟨j + 1, by omega⟩ :=
          ⟨fun r hr => (hzjaway r hr).symm, hH.2.2⟩
        have hzjy : (∀ r : Fin (n + 1), r.val ≠ j → zi.1 r = y.1 r) ∧
            zi.1 ⟨j - 1, by omega⟩ = zi.1 ⟨j + 1, by omega⟩ := by
          constructor
          · intro r hrj
            by_cases hri : r.val = i
            · have hr' : r = (⟨i, by omega⟩ : Fin (n + 1)) := Fin.ext hri
              simpa only [hr'] using hzicenter
            · exact (hziaway r hri).trans (hH.1 r hri hrj)
          · calc
              zi.1 ⟨j - 1, by omega⟩ = x.1 ⟨j - 1, by omega⟩ :=
                hziaway _ (by simp only [Fin.val_mk]; omega)
              _ = x.1 ⟨j + 1, by omega⟩ := hH.2.2
              _ = zi.1 ⟨j + 1, by omega⟩ :=
                (hziaway _ (by simp only [Fin.val_mk]; omega)).symm
        have hziy : (∀ r : Fin (n + 1), r.val ≠ i → zj.1 r = y.1 r) ∧
            zj.1 ⟨i - 1, by omega⟩ = zj.1 ⟨i + 1, by omega⟩ := by
          constructor
          · intro r hri
            by_cases hrj : r.val = j
            · have hr' : r = (⟨j, by omega⟩ : Fin (n + 1)) := Fin.ext hrj
              simpa only [hr'] using hzjcenter
            · exact (hzjaway r hrj).trans (hH.1 r hri hrj)
          · calc
              zj.1 ⟨i - 1, by omega⟩ = x.1 ⟨i - 1, by omega⟩ :=
                hzjaway _ (by simp only [Fin.val_mk]; omega)
              _ = x.1 ⟨i + 1, by omega⟩ := hH.2.1
              _ = zj.1 ⟨i + 1, by omega⟩ :=
                (hzjaway _ (by simp only [Fin.val_mk]; omega)).symm
        have uniqI (v : LegalPath R n s t) (hnon : Pi x v * Pj v y ≠ 0) : v = zi := by
          have ha : Pi x v ≠ 0 := by intro he; exact hnon (by rw [he, zero_mul])
          have hb : Pj v y ≠ 0 := by intro he; exact hnon (by rw [he, mul_zero])
          have hsi := support i hi x v ha
          have hsj := support j hj v y hb
          have haway : ∀ r : Fin (n + 1), r.val ≠ i → v.1 r = zi.1 r := by
            intro r hr
            exact (hsi.1 r hr).symm.trans (hziaway r hr).symm
          have hcenter : v.1 ⟨i, by omega⟩ = zi.1 ⟨i, by omega⟩ := by
            calc
              v.1 ⟨i, by omega⟩ = y.1 ⟨i, by omega⟩ :=
                hsj.1 _ (by simp only [Fin.val_mk]; omega)
              _ = zi.1 ⟨i, by omega⟩ := hzicenter.symm
          exact local_ext i hi v zi haway hcenter
        have uniqJ (v : LegalPath R n s t) (hnon : Pj x v * Pi v y ≠ 0) : v = zj := by
          have ha : Pj x v ≠ 0 := by intro he; exact hnon (by rw [he, zero_mul])
          have hb : Pi v y ≠ 0 := by intro he; exact hnon (by rw [he, mul_zero])
          have hsj := support j hj x v ha
          have hsi := support i hi v y hb
          have haway : ∀ r : Fin (n + 1), r.val ≠ j → v.1 r = zj.1 r := by
            intro r hr
            exact (hsj.1 r hr).symm.trans (hzjaway r hr).symm
          have hcenter : v.1 ⟨j, by omega⟩ = zj.1 ⟨j, by omega⟩ := by
            calc
              v.1 ⟨j, by omega⟩ = y.1 ⟨j, by omega⟩ :=
                hsi.1 _ (by simp only [Fin.val_mk]; omega)
              _ = zj.1 ⟨j, by omega⟩ := hzjcenter.symm
          exact local_ext j hj v zj haway hcenter
        have hsumI : (∑ v : LegalPath R n s t, Pi x v * Pj v y) =
            Pi x zi * Pj zi y := by
          apply Finset.sum_eq_single zi
          · intro v _ hv
            by_contra hnon
            exact hv (uniqI v hnon)
          · intro hznot
            exact (hznot (Finset.mem_univ zi)).elim
        have hsumJ : (∑ v : LegalPath R n s t, Pj x v * Pi v y) =
            Pj x zj * Pi zj y := by
          apply Finset.sum_eq_single zj
          · intro v _ hv
            by_contra hnon
            exact hv (uniqJ v hnon)
          · intro hznot
            exact (hznot (Finset.mem_univ zj)).elim
        have hcoefI : Pi x zi = Pi zj y := by
          unfold Pi pathProjection
          rw [if_pos hxi, if_pos hziy, hzicenter,
            hzjaway ⟨i, by omega⟩ (by simp only [Fin.val_mk]; omega),
            hzjaway ⟨i - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)]
        have hcoefJ : Pj zi y = Pj x zj := by
          unfold Pj pathProjection
          rw [if_pos hzjy, if_pos hxj,
            hziaway ⟨j, by omega⟩ (by simp only [Fin.val_mk]; omega),
            hziaway ⟨j - 1, by omega⟩ (by simp only [Fin.val_mk]; omega),
            hzjcenter]
        calc
          (∑ v : LegalPath R n s t, Pi x v * Pj v y) = Pi x zi * Pj zi y := hsumI
          _ = Pj x zj * Pi zj y := by rw [hcoefI, hcoefJ]; ring
          _ = ∑ v : LegalPath R n s t, Pj x v * Pi v y := hsumJ.symm
      · have hleft (z : LegalPath R n s t) : Pi x z * Pj z y = 0 := by
          by_contra hnon
          exact hH (forward z hnon)
        have hright (z : LegalPath R n s t) : Pj x z * Pi z y = 0 := by
          by_contra hnon
          exact hH (reverse z hnon)
        calc
          (∑ z : LegalPath R n s t, Pi x z * Pj z y) = 0 := by
            apply Finset.sum_eq_zero
            intro z _
            exact hleft z
          _ = ∑ z : LegalPath R n s t, Pj x z * Pi z y := by
            symm
            apply Finset.sum_eq_zero
            intro z _
            exact hright z
    intro i j hi hj hdist
    rcases hdist with hij | hji
    · exact ordered i j hi hj hij
    · exact (ordered j i hj hi hji).symm

/-- The unnormalized box sine vector is an eigenvector of zero-boundary nearest-neighbour
averaging with eigenvalue `cos (π / (N+1))`. This is an attainment witness, not an optimality
statement. -/
private theorem sine_reference_eigenvector (N : ℕ) (m : Fin N) :
    let theta := Real.pi / (N + 1 : ℝ)
    let c : Fin N → ℝ := fun i => Real.sin ((i.val + 1) * theta)
    ((if _h : 0 < m.val then
        c ⟨m.val - 1, lt_of_le_of_lt (Nat.sub_le ..) m.isLt⟩ else 0) +
      (if _h : m.val + 1 < N then c ⟨m.val + 1, _h⟩ else 0)) / 2 =
      Real.cos theta * c m := by
  dsimp only
  let theta := Real.pi / (N + 1 : ℝ)
  have htrig (x : ℝ) :
      (Real.sin (x - theta) + Real.sin (x + theta)) / 2 =
        Real.cos theta * Real.sin x := by
    rw [Real.sin_sub, Real.sin_add]
    ring
  have hleft :
      (if _h : 0 < m.val then
          Real.sin (((((m.val - 1 : ℕ) : ℝ) + 1) * theta)) else 0) =
        Real.sin (m.val * theta) := by
    by_cases hl : 0 < m.val
    · simp only [hl, ↓reduceDIte]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ m.val)]
      norm_num
    · have hm0 : m.val = 0 := by omega
      simp [hm0]
  have hright :
      (if _h : m.val + 1 < N then
          Real.sin (((((m.val + 1 : ℕ) : ℝ) + 1) * theta)) else 0) =
        Real.sin ((m.val + 2) * theta) := by
    by_cases hr : m.val + 1 < N
    · simp only [hr, ↓reduceDIte]
      congr 1
      push_cast
      ring
    · have hm : m.val + 1 = N := by omega
      simp only [hr, ↓reduceDIte]
      symm
      have harg : (((m.val : ℝ) + 2) * theta) = Real.pi := by
        dsimp [theta]
        have hmR : (m.val : ℝ) + 1 = N := by exact_mod_cast hm
        rw [show (m.val : ℝ) + 2 = (N : ℝ) + 1 by linarith]
        field_simp
      rw [harg]
      exact Real.sin_pi
  change
    ((if _h : 0 < m.val then
        Real.sin (((((m.val - 1 : ℕ) : ℝ) + 1) * theta)) else 0) +
      (if _h : m.val + 1 < N then
        Real.sin (((((m.val + 1 : ℕ) : ℝ) + 1) * theta)) else 0)) / 2 =
      Real.cos theta * Real.sin (((m.val : ℝ) + 1) * theta)
  rw [hleft, hright]
  convert htrig (((m.val + 1 : ℕ) : ℝ) * theta) using 1 <;> push_cast <;> ring

private theorem μ_pos (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (a : Fin (ℓ - 1)) : 0 < mu ℓ a := by
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have ha : (a.val : ℝ) + 1 < ℓ := by
    exact_mod_cast (show a.val + 1 < ℓ by omega)
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos (by positivity) Real.pi_pos) hl
  · exact (div_lt_iff₀ hl).2 (by nlinarith [Real.pi_pos])

private theorem perron_frobenius (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (a : Fin (ℓ - 1)) :
    (∑ b : Fin (ℓ - 1) with adj ℓ a b, mu ℓ b) = delta ℓ * mu ℓ a := by
  have hup : (∑ b : Fin (ℓ - 1), if a.val + 1 = b.val then mu ℓ b else 0) =
      (if h : a.val + 1 < ℓ - 1 then mu ℓ ⟨a.val + 1, h⟩ else 0) := by
    split_ifs with ha
    · let c : Fin (ℓ - 1) := ⟨a.val + 1, ha⟩
      rw [Finset.sum_eq_single c]
      · simp [c]
      · intro b _ hbc
        have hb : a.val + 1 ≠ b.val := by
          intro hb
          exact hbc (Fin.ext hb.symm)
        simp [hb]
      · simp
    · apply Finset.sum_eq_zero
      intro b _
      have hb : a.val + 1 ≠ b.val := by omega
      simp [hb]
  have hdown : (∑ b : Fin (ℓ - 1), if b.val + 1 = a.val then mu ℓ b else 0) =
      (if h : 0 < a.val then mu ℓ ⟨a.val - 1, by omega⟩ else 0) := by
    split_ifs with ha
    · let c : Fin (ℓ - 1) := ⟨a.val - 1, by omega⟩
      rw [Finset.sum_eq_single c]
      · have he : c.val + 1 = a.val := by dsimp [c]; omega
        simp [he, c]
      · intro b _ hbc
        have hb : b.val + 1 ≠ a.val := by
          intro hb
          apply hbc
          apply Fin.ext
          dsimp [c]
          omega
        simp [hb]
      · simp
    · apply Finset.sum_eq_zero
      intro b _
      have hb : b.val + 1 ≠ a.val := by omega
      simp [hb]
  have hsplit : (∑ b : Fin (ℓ - 1) with adj ℓ a b, mu ℓ b) =
      (∑ b : Fin (ℓ - 1), if a.val + 1 = b.val then mu ℓ b else 0) +
      (∑ b : Fin (ℓ - 1), if b.val + 1 = a.val then mu ℓ b else 0) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    simp only [adj, SimpleGraph.pathGraph_adj]
    by_cases h1 : a.val + 1 = b.val <;> by_cases h2 : b.val + 1 = a.val
    · omega
    all_goals simp [h1, h2]
  have hcast : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by
    exact_mod_cast (show ℓ - 1 + 1 = ℓ by omega)
  have hs := sine_reference_eigenvector (ℓ - 1) a
  dsimp only at hs
  rw [hcast] at hs
  simp only [← mul_div_assoc] at hs
  change ((if h : 0 < a.val then mu ℓ ⟨a.val - 1, by omega⟩ else 0) +
    (if h : a.val + 1 < ℓ - 1 then mu ℓ ⟨a.val + 1, h⟩ else 0)) / 2 =
    Real.cos (Real.pi / ℓ) * mu ℓ a at hs
  rw [hsplit, hup, hdown]
  unfold delta
  linarith only [hs]

private theorem δ_pos (ℓ : ℕ) (hℓ : 4 ≤ ℓ) : 0 < delta ℓ := by
  have hl : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hp := Real.pi_pos
  have ht : Real.pi / (ℓ : ℝ) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left hp.le (by norm_num) hl
  unfold delta
  apply mul_pos (by norm_num)
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have : 0 < Real.pi / (ℓ : ℝ) := div_pos hp (by linarith)
    linarith
  · linarith

private theorem E_square (ℓ n : ℕ) (h₂ : 2 ≤ ℓ) (hℓ : 4 ≤ ℓ)
    (t : Fin (ℓ - 1)) (j : ℕ) :
    E ℓ n h₂ t j * E ℓ n h₂ t j = (delta ℓ : ℂ) • E ℓ n h₂ t j := by
  unfold E
  split_ifs with hj
  · have hsymm : Std.Symm (adj ℓ) := ⟨fun _ _ h => (SimpleGraph.pathGraph (ℓ - 1)).adj_symm h⟩
    have hp := (weighted_legal_path_temperley_lieb (adj ℓ) hsymm (mu ℓ)
      (μ_pos ℓ h₂) (delta ℓ) (δ_pos ℓ hℓ) (perron_frobenius ℓ h₂)
      (n + 1) (v1 ℓ h₂) t).1 (j + 1) ⟨by omega, by omega⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, hp.2]
  · simp

private theorem α_data (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    alpha ℓ ≠ 0 ∧ (delta ℓ : ℂ) = -(alpha ℓ ^ 2 + (alpha ℓ)⁻¹ ^ 2) ∧
      alpha ℓ ^ 2 ≠ 1 ∧ alpha ℓ ^ 6 ≠ 1 := by
  have hs : alpha ℓ ^ 2 = -Complex.exp (-((Real.pi / ℓ : ℝ) : ℂ) * Complex.I) := by
    unfold alpha
    rw [mul_pow, Complex.I_sq, ← Complex.exp_nat_mul]
    push_cast
    field_simp
  have hi : (alpha ℓ)⁻¹ ^ 2 = -Complex.exp (((Real.pi / ℓ : ℝ) : ℂ) * Complex.I) := by
    rw [inv_pow, hs, inv_neg, ← Complex.exp_neg]
    congr 2
    ring
  have hd : (delta ℓ : ℂ) = -(alpha ℓ ^ 2 + (alpha ℓ)⁻¹ ^ 2) := by
    rw [hs, hi, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, delta, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have h6 : alpha ℓ ^ 6 = -Complex.exp (-(((3 * (Real.pi / ℓ)) : ℝ) : ℂ) * Complex.I) := by
    rw [show 6 = 2 * 3 by norm_num, pow_mul, hs, neg_pow]
    norm_num
    rw [← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hl : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have ht : Real.pi / (ℓ : ℝ) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hl
  have hsin (x : ℝ) (hx : 0 < x) (hxp : x < Real.pi) :
      -Complex.exp (-(x : ℂ) * Complex.I) ≠ 1 := by
    intro he
    have hm := congrArg Complex.im he
    rw [Complex.exp_mul_I] at hm
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.neg_im, Complex.neg_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_im, mul_zero, add_zero, zero_add, mul_one, neg_neg] at hm
    exact (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx hxp)) hm
  refine ⟨mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _), hd, ?_, ?_⟩
  · rw [hs]
    exact hsin _ (by positivity) (by linarith [Real.pi_pos])
  · rw [h6]
    exact hsin _ (by positivity) (by linarith [Real.pi_pos])

private theorem E_triple (ℓ n : ℕ) (h₂ : 2 ≤ ℓ) (hℓ : 4 ≤ ℓ)
    (hn : 3 ≤ n) (t : Fin (ℓ - 1)) :
    E ℓ n h₂ t 0 * E ℓ n h₂ t 1 * E ℓ n h₂ t 0 = E ℓ n h₂ t 0 := by
  have hsymm : Std.Symm (adj ℓ) := ⟨fun _ _ h => (SimpleGraph.pathGraph (ℓ - 1)).adj_symm h⟩
  have hp := (weighted_legal_path_temperley_lieb (adj ℓ) hsymm (mu ℓ)
    (μ_pos ℓ h₂) (delta ℓ) (δ_pos ℓ hℓ) (perron_frobenius ℓ h₂)
    (n + 1) (v1 ℓ h₂) t).2.1 1 ⟨by omega, by omega⟩
  have h0 : (0 : ℕ) < n := by omega
  have h1 : (1 : ℕ) < n := by omega
  simp only [E, dif_pos h0, dif_pos h1]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [hp]
  simp only [smul_smul]
  congr 1
  have hd : (delta ℓ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (δ_pos ℓ hℓ))
  field_simp

private theorem ρ_inverse (ℓ n : ℕ) (h₂ : 2 ≤ ℓ) (hℓ : 4 ≤ ℓ)
    (t : Fin (ℓ - 1)) (j : ℕ) :
    (rho ℓ n h₂ t j)⁻¹ = (alpha ℓ)⁻¹ • 1 + alpha ℓ • E ℓ n h₂ t j ∧
      rho ℓ n h₂ t j * (rho ℓ n h₂ t j)⁻¹ = 1 ∧
      (rho ℓ n h₂ t j)⁻¹ * rho ℓ n h₂ t j = 1 := by
  have ha := (α_data ℓ hℓ).1
  have hd := (α_data ℓ hℓ).2.1
  have hx : rho ℓ n h₂ t j * ((alpha ℓ)⁻¹ • 1 + alpha ℓ • E ℓ n h₂ t j) = 1 := by
    unfold rho
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      E_square ℓ n h₂ hℓ t j, smul_smul]
    rw [hd]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hu := Matrix.isUnit_det_of_right_inverse hx
  exact ⟨Matrix.inv_eq_right_inv hx, Matrix.mul_nonsing_inv _ hu,
    Matrix.nonsing_inv_mul _ hu⟩

private theorem seed_zero_polynomial (ℓ n : ℕ) (h₂ : 2 ≤ ℓ) (hℓ : 4 ≤ ℓ)
    (t : Fin (ℓ - 1)) :
    (seed ℓ n h₂ t 0 - alpha ℓ ^ 2 • 1) *
      (seed ℓ n h₂ t 0 - (alpha ℓ)⁻¹ ^ 6 • 1) = 0 := by
  have ha := (α_data ℓ hℓ).1
  have hd := (α_data ℓ hℓ).2.1
  simp only [seed, rho, sub_mul, mul_sub, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, E_square ℓ n h₂ hℓ t 0, smul_smul]
  rw [hd]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
    smul_eq_mul]
  field_simp
  ring

private theorem no_fixed_seed (ℓ n : ℕ) (h₂ : 2 ≤ ℓ) (hℓ : 4 ≤ ℓ)
    (t : Fin (ℓ - 1)) (j : ℕ) (v : Sector ℓ n h₂ t → ℂ)
    (hv : seed ℓ n h₂ t j *ᵥ v = v) : v = 0 := by
  have ha2 := (α_data ℓ hℓ).2.2.1
  have ha6 := (α_data ℓ hℓ).2.2.2
  have hai6 : (alpha ℓ)⁻¹ ^ 6 ≠ 1 := by
    rw [inv_pow]
    intro h
    apply ha6
    simpa using congrArg (fun z : ℂ => z⁻¹) h
  induction j generalizing v with
  | zero =>
    have h := congrArg (fun M : Matrix (Sector ℓ n h₂ t) (Sector ℓ n h₂ t) ℂ => M *ᵥ v)
      (seed_zero_polynomial ℓ n h₂ hℓ t)
    rw [← Matrix.mulVec_mulVec] at h
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_smul, hv, Matrix.zero_mulVec] at h
    have he : ((1 - alpha ℓ ^ 2) * (1 - (alpha ℓ)⁻¹ ^ 6)) • v = 0 := by
      calc
        _ = v - alpha ℓ ^ 2 • v - (alpha ℓ)⁻¹ ^ 6 • (v - alpha ℓ ^ 2 • v) := by module
        _ = 0 := h
    exact (smul_eq_zero.mp he).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha2)) (sub_ne_zero.mpr (Ne.symm hai6)))
  | succ j ih =>
    have hu := ρ_inverse ℓ n h₂ hℓ t (j + 1)
    have h := congrArg (fun z => (rho ℓ n h₂ t (j + 1))⁻¹ *ᵥ z) hv
    simp only [seed, s, Matrix.mulVec_mulVec, ← mul_assoc, hu.2.2, one_mul] at h
    rw [← Matrix.mulVec_mulVec] at h
    have hz := ih _ h
    calc
      v = (rho ℓ n h₂ t (j + 1) * (rho ℓ n h₂ t (j + 1))⁻¹) *ᵥ v := by
        rw [hu.2.1, Matrix.one_mulVec]
      _ = rho ℓ n h₂ t (j + 1) *ᵥ ((rho ℓ n h₂ t (j + 1))⁻¹ *ᵥ v) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hz, Matrix.mulVec_zero]

private theorem loop_path (ℓ n : ℕ) (h₂ : 2 ≤ ℓ)
    (hn : 3 ≤ n) (t : Fin (ℓ - 1)) (hdim : 2 ≤ Fintype.card (Sector ℓ n h₂ t)) :
    ∃ p : Sector ℓ n h₂ t, (p.1 ⟨2, by omega⟩).val = 0 := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have ascend (z : Sector ℓ (N + 3) h₂ t)
      (hz : ∀ k : Fin (N + 4), (z.1 k.castSucc).val + 1 = (z.1 k.succ).val) :
      ∀ k : Fin (N + 5), (z.1 k).val = k.val := by
    intro k
    induction k using Fin.induction with
    | zero => simpa [v1] using congrArg Fin.val z.2.1
    | succ k hk =>
      have he := hz k
      simp only [Fin.val_succ]
      simp only [Fin.val_castSucc] at hk
      omega
  have bad : ∃ z : Sector ℓ (N + 3) h₂ t, ∃ k : Fin (N + 4),
      (z.1 k.succ).val + 1 = (z.1 k.castSucc).val := by
    by_contra hb
    push Not at hb
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (show 1 <
      Fintype.card (Sector ℓ (N + 3) h₂ t) by omega)
    have hz (z : Sector ℓ (N + 3) h₂ t) (k : Fin (N + 4)) :
        (z.1 k.castSucc).val + 1 = (z.1 k.succ).val :=
      (SimpleGraph.pathGraph_adj.mp (z.2.2.2 k)).resolve_right (hb z k)
    apply hxy
    apply Subtype.ext
    funext k
    apply Fin.ext
    rw [ascend x (hz x), ascend y (hz y)]
  obtain ⟨x, k, hk⟩ := bad
  let P : ℕ → Prop := fun i => ∃ hi : i < N + 4,
    (x.1 ⟨i + 1, by omega⟩).val + 1 = (x.1 ⟨i, by omega⟩).val
  have hex : ∃ i, P i := ⟨k.val, k.isLt, hk⟩
  let i := Nat.find hex
  obtain ⟨hi, hdown⟩ : P i := Nat.find_spec hex
  have hpre : ∀ j (hj : j ≤ i), (x.1 ⟨j, by omega⟩).val = j := by
    intro j
    induction j with
    | zero => intro hj; simpa [v1] using congrArg Fin.val x.2.1
    | succ j ih =>
      intro hj
      have hji : j < i := by omega
      have hnot : ¬P j := Nat.find_min hex hji
      have he := SimpleGraph.pathGraph_adj.mp (x.2.2.2 ⟨j, by omega⟩)
      have hup : (x.1 ⟨j, by omega⟩).val + 1 = (x.1 ⟨j + 1, by omega⟩).val := by
        rcases he with he | he
        · exact he
        · exact False.elim (hnot ⟨by omega, he⟩)
      have hjv := ih (by omega)
      omega
  have hiv := hpre i le_rfl
  have hpos : 0 < i := by omega
  have hflank : x.1 ⟨i - 1, by omega⟩ = x.1 ⟨i + 1, by omega⟩ := by
    apply Fin.ext
    have hprev := hpre (i - 1) (by omega)
    omega
  let y : Fin (N + 3) → Fin (ℓ - 1) := fun j =>
    if hj : j.val < i then x.1 ⟨j.val, by omega⟩ else x.1 ⟨j.val + 2, by omega⟩
  have hy0 : y 0 = v1 ℓ h₂ := by
    simpa [y, hpos] using x.2.1
  have hyend : y (Fin.last (N + 2)) = t := by
    dsimp only [y, Fin.val_last]
    split_ifs with he
    · have hie : i = N + 3 := by omega
      have heq : x.1 ⟨N + 2, by omega⟩ = x.1 (Fin.last (N + 4)) := by
        have e0 : (⟨N + 2, by omega⟩ : Fin (N + 5)) = ⟨i - 1, by omega⟩ :=
          Fin.ext (by change N + 2 = i - 1; omega)
        have e1 : Fin.last (N + 4) = (⟨i + 1, by omega⟩ : Fin (N + 5)) :=
          Fin.ext (by change N + 4 = i + 1; omega)
        exact (congrArg x.1 e0).trans (hflank.trans (congrArg x.1 e1).symm)
      exact heq.trans x.2.2.1
    · exact x.2.2.1
  have hyedge (j : Fin (N + 2)) : adj ℓ (y j.castSucc) (y j.succ) := by
    dsimp only [y, Fin.val_castSucc, Fin.val_succ]
    split_ifs with hj hj'
    · exact x.2.2.2 ⟨j.val, by omega⟩
    · have heq : x.1 ⟨j.val, by omega⟩ = x.1 ⟨j.val + 2, by omega⟩ := by
        have e0 : (⟨j.val, by omega⟩ : Fin (N + 5)) = ⟨i - 1, by omega⟩ :=
          Fin.ext (by change j.val = i - 1; omega)
        have e1 : (⟨j.val + 2, by omega⟩ : Fin (N + 5)) = ⟨i + 1, by omega⟩ :=
          Fin.ext (by change j.val + 2 = i + 1; omega)
        exact (congrArg x.1 e0).trans (hflank.trans (congrArg x.1 e1).symm)
      rw [heq]
      exact x.2.2.2 ⟨j.val + 2, by omega⟩
    · omega
    · exact x.2.2.2 ⟨j.val + 2, by omega⟩
  let z : Fin (N + 5) → Fin (ℓ - 1) := fun j =>
    if hj : j.val < 2 then ⟨j.val, by omega⟩ else y ⟨j.val - 2, by omega⟩
  have hz0 : z 0 = v1 ℓ h₂ := by simp [z, v1]
  have hzend : z (Fin.last (N + 4)) = t := by
    have hne : ¬N + 4 < 2 := by omega
    simpa [z, hne, Fin.last] using hyend
  have hzedge (j : Fin (N + 4)) : adj ℓ (z j.castSucc) (z j.succ) := by
    by_cases h0 : j.val = 0
    · simp [z, h0, adj, SimpleGraph.pathGraph_adj]
    · by_cases h1 : j.val = 1
      · simp [z, h1, hy0, adj, SimpleGraph.pathGraph_adj, v1]
      · have hj : ¬j.val < 2 := by omega
        have hj' : ¬j.val + 1 < 2 := by omega
        simp only [z, Fin.val_castSucc, Fin.val_succ, dif_neg hj, dif_neg hj']
        have e : (⟨j.val + 1 - 2, by omega⟩ : Fin (N + 3)) =
            (⟨j.val - 2, by omega⟩ : Fin (N + 2)).succ :=
          Fin.ext (by change j.val + 1 - 2 = j.val - 2 + 1; omega)
        rw [e]
        exact hyedge ⟨j.val - 2, by omega⟩
  refine ⟨⟨z, hz0, hzend, hzedge⟩, ?_⟩
  change (z ⟨2, by omega⟩).val = 0
  simpa [z, v1] using congrArg Fin.val hy0

private theorem first_projection (ℓ n : ℕ) (h₂ : 2 ≤ ℓ) (hℓ : 4 ≤ ℓ)
    (hn : 3 ≤ n) (t : Fin (ℓ - 1)) (p : Sector ℓ n h₂ t)
    (hp : (p.1 ⟨2, by omega⟩).val = 0) :
    E ℓ n h₂ t 0 *ᵥ Pi.single p 1 = (delta ℓ : ℂ) • Pi.single p 1 := by
  have first (x : Sector ℓ n h₂ t) : (x.1 ⟨1, by omega⟩).val = 1 := by
    have he := x.2.2.2 (0 : Fin (n + 1))
    change adj ℓ (x.1 0) (x.1 ⟨1, by omega⟩) at he
    have hx0 : (x.1 0).val = 0 := by simpa [v1] using congrArg Fin.val x.2.1
    simp only [adj, SimpleGraph.pathGraph_adj] at he
    omega
  have hp0 : p.1 ⟨0, by omega⟩ = v1 ℓ h₂ := p.2.1
  have hflank : p.1 ⟨0, by omega⟩ = p.1 ⟨2, by omega⟩ := by
    apply Fin.ext
    simpa only [hp0, v1] using hp.symm
  have hm : mu ℓ (p.1 ⟨1, by omega⟩) = delta ℓ * mu ℓ (v1 ℓ h₂) := by
    simp only [mu, delta, first p, v1, Fin.val_mk, Nat.cast_one, Nat.cast_zero,
      zero_add, one_mul]
    rw [show ((1 : ℝ) + 1) * Real.pi / ℓ = 2 * (Real.pi / ℓ) by ring,
      Real.sin_two_mul]
    ring
  have h0 : (0 : ℕ) < n := by omega
  rw [Matrix.mulVec_single_one]
  ext x
  change E ℓ n h₂ t 0 x p = (delta ℓ : ℂ) * (Pi.single p 1 : Sector ℓ n h₂ t → ℂ) x
  by_cases hxp : x = p
  · subst x
    simp only [E, dif_pos h0, Matrix.smul_apply, smul_eq_mul, pathProjection,
      Pi.single_eq_same]
    rw [if_pos ⟨fun _ _ => True.intro, hflank⟩]
    rw [Real.sqrt_mul_self (μ_pos ℓ h₂ _).le, hp0, hm]
    rw [div_self (mul_ne_zero (ne_of_gt (δ_pos ℓ hℓ)) (ne_of_gt (μ_pos ℓ h₂ _)))]
    simp
  · have haway : ¬(∀ k : Fin (n + 2), k.val ≠ 1 → x.1 k = p.1 k) := by
      intro he
      apply hxp
      apply Subtype.ext
      funext k
      by_cases hk : k.val = 1
      · have hk' : k = (⟨1, by omega⟩ : Fin (n + 2)) := Fin.ext hk
        exact (congrArg x.1 hk').trans
          ((Fin.ext ((first x).trans (first p).symm)).trans (congrArg p.1 hk').symm)
      · exact he k hk
    simp only [E, dif_pos h0, Matrix.smul_apply, smul_eq_mul, pathProjection]
    rw [if_neg (fun he => haway he.1)]
    simp [hxp]

private noncomputable def pairVec {X : Type*} (n : ℕ) (x y : X → ℂ) (i : Fin n × X) : ℂ :=
  if i.1.val = 0 then x i.2 else if i.1.val = 1 then y i.2 else 0

private theorem block_action {X : Type*} [Fintype X] [DecidableEq X]
    (n : ℕ) (hn : 2 ≤ n) (U G H : Matrix X X ℂ) (x y : X → ℂ) :
    lmBlock n U G H *ᵥ pairVec n x y =
      pairVec n ((U * G) *ᵥ y) (U *ᵥ x + (U * (1 - H)) *ᵥ y) := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne (by change 0 ≠ 1; decide)
  ext ⟨i, p⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  let f : Fin n → ℂ := fun j => ∑ q : X,
    lmBlock n U G H (i, p) (j, q) * pairVec n x y (j, q)
  have hs : (∑ j : Fin n, f j) = f i0 + f i1 := by
    have hz (j : Fin n) (_ : j ∈ Finset.univ)
        (hj : j ∉ ({i0, i1} : Finset (Fin n))) : f j = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 : j.val ≠ 0 := fun he => hj.1 (Fin.ext he)
      have h1 : j.val ≠ 1 := fun he => hj.2 (Fin.ext he)
      simp [f, pairVec, h0, h1]
    have h := Finset.sum_subset (Finset.subset_univ {i0, i1}) hz
    simpa [h01] using h.symm
  change (∑ j : Fin n, f j) = _
  rw [hs]
  by_cases hi0 : i.val = 0
  · simp [f, lmBlock, pairVec, i0, i1, hi0, Matrix.mulVec, dotProduct]
  · by_cases hi1 : i.val = 1
    · simp [f, lmBlock, pairVec, i0, i1, hi1, Matrix.mulVec, dotProduct]
    · simp [f, lmBlock, pairVec, i0, i1, hi0, hi1, Fin.ext_iff]

private theorem local_vectors (ℓ n : ℕ) (h₂ : 2 ≤ ℓ) (hℓ : 4 ≤ ℓ)
    (hn : 3 ≤ n) (t : Fin (ℓ - 1)) (hdim : 2 ≤ Fintype.card (Sector ℓ n h₂ t)) :
    ∃ f0 f1 : Sector ℓ n h₂ t → ℂ, f1 ≠ 0 ∧
      rho ℓ n h₂ t 0 *ᵥ f0 = b ℓ • f0 ∧
      rho ℓ n h₂ t 0 *ᵥ f1 = alpha ℓ • f0 + alpha ℓ • f1 ∧
      rho ℓ n h₂ t 1 *ᵥ f0 = alpha ℓ • f0 + (alpha ℓ)⁻¹ ^ 3 • f1 ∧
      rho ℓ n h₂ t 1 *ᵥ f1 = b ℓ • f1 ∧
      (rho ℓ n h₂ t 1)⁻¹ *ᵥ f0 = (alpha ℓ)⁻¹ • f0 + (alpha ℓ)⁻¹ • f1 ∧
      (rho ℓ n h₂ t 1)⁻¹ *ᵥ f1 = (-alpha ℓ ^ 3) • f1 := by
  obtain ⟨p, hp⟩ := loop_path ℓ n h₂ hn t hdim
  let f0 : Sector ℓ n h₂ t → ℂ := Pi.single p 1
  let f1 := alpha ℓ ^ 2 • (E ℓ n h₂ t 1 *ᵥ f0)
  have ha := (α_data ℓ hℓ).1
  have hd := (α_data ℓ hℓ).2.1
  have hδ : (delta ℓ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (δ_pos ℓ hℓ))
  have he0 : E ℓ n h₂ t 0 *ᵥ f0 = (delta ℓ : ℂ) • f0 :=
    first_projection ℓ n h₂ hℓ hn t p hp
  have he10 : E ℓ n h₂ t 0 *ᵥ (E ℓ n h₂ t 1 *ᵥ f0) = f0 := by
    have h := congrArg (fun M : Matrix (Sector ℓ n h₂ t) (Sector ℓ n h₂ t) ℂ => M *ᵥ f0)
      (E_triple ℓ n h₂ hℓ hn t)
    simp only [← Matrix.mulVec_mulVec, he0, Matrix.mulVec_smul] at h
    have h' := congrArg (fun v => (delta ℓ : ℂ)⁻¹ • v) h
    simpa only [smul_smul, inv_mul_cancel₀ hδ, one_smul] using h'
  have he01 : E ℓ n h₂ t 0 *ᵥ f1 = alpha ℓ ^ 2 • f0 := by
    dsimp only [f1]
    rw [Matrix.mulVec_smul, he10]
  have he11 : E ℓ n h₂ t 1 *ᵥ f1 = (delta ℓ : ℂ) • f1 := by
    dsimp only [f1]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, E_square ℓ n h₂ hℓ t 1,
      Matrix.smul_mulVec]
    simp only [smul_smul]
    congr 1
    ring
  have hf0 : f0 ≠ 0 := by
    intro h
    have h' := congrFun h p
    simp [f0] at h'
  have hf1 : f1 ≠ 0 := by
    intro h
    change alpha ℓ ^ 2 • (E ℓ n h₂ t 1 *ᵥ f0) = 0 at h
    have hz := (smul_eq_zero.mp h).resolve_left (pow_ne_zero 2 ha)
    rw [hz, Matrix.mulVec_zero] at he10
    exact hf0 he10.symm
  have hdiag : alpha ℓ + (alpha ℓ)⁻¹ * (delta ℓ : ℂ) = b ℓ := by
    rw [hd]
    unfold b
    field_simp
    ring
  have hid : (alpha ℓ)⁻¹ + alpha ℓ * (delta ℓ : ℂ) = -alpha ℓ ^ 3 := by
    rw [hd]
    field_simp
    ring
  refine ⟨f0, f1, hf1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rho, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he0,
      smul_smul, ← add_smul, hdiag]
  · simp only [rho, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he01,
      smul_smul]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  · simp only [rho, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, f1,
      smul_smul]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  · simp only [rho, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he11,
      smul_smul, ← add_smul, hdiag]
  · rw [(ρ_inverse ℓ n h₂ hℓ t 1).1]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, f1,
      smul_smul]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  · rw [(ρ_inverse ℓ n h₂ hℓ t 1).1]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he11,
      smul_smul, ← add_smul, hid]

private theorem sector_jordan (ℓ n : ℕ) (h₂ : 2 ≤ ℓ) (hℓ : 4 ≤ ℓ)
    (hn : 3 ≤ n) (t : Fin (ℓ - 1)) (hdim : 2 ≤ Fintype.card (Sector ℓ n h₂ t)) :
    ∃ w : Fin n × Sector ℓ n h₂ t → ℂ,
      (S1 ℓ n h₂ t - b ℓ • 1) *ᵥ ((S1 ℓ n h₂ t - b ℓ • 1) *ᵥ w) = 0 ∧
      (S1 ℓ n h₂ t - b ℓ • 1) *ᵥ w ≠ 0 := by
  obtain ⟨f0, f1, hf1, h00, h01, h10, h11, hi0, hi1⟩ :=
    local_vectors ℓ n h₂ hℓ hn t hdim
  let a := alpha ℓ
  have ha : a ≠ 0 := (α_data ℓ hℓ).1
  have hα : alpha ℓ ≠ 0 := ha
  let W := pairVec n
    ((-a ^ 5 * (a ^ 2 + 1) * (a ^ 8 - a ^ 6 - a ^ 4 - a ^ 2 + 1)) • f0 +
      (a * (2 * a ^ 6 + a ^ 4 - 1)) • f1)
    ((-a ^ 11 * (a ^ 2 + 1)) • f0)
  let V := pairVec n
    ((-a ^ 2 * (a ^ 4 - 1) * (a ^ 6 - 1)) • f0 +
      (a⁻¹ ^ 2 * (a ^ 6 - 1)) • f1)
    ((a ^ 6 - 1) • f1)
  have hW : (S1 ℓ n h₂ t - b ℓ • 1) *ᵥ W = V := by
    dsimp only [S1, seed, s, W, V]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      block_action n (by omega)]
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      h00, h01, h10, h11, hi0]
    ext ⟨i, p⟩
    simp only [pairVec, Pi.sub_apply, Pi.smul_apply]
    split_ifs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
      dsimp only [a]
      field_simp
      ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b]
      dsimp only [a]
      ring_nf
      field_simp [hα]
      ring
    · simp
  have hV : (S1 ℓ n h₂ t - b ℓ • 1) *ᵥ V = 0 := by
    dsimp only [S1, seed, s, V]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      block_action n (by omega)]
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      h00, h01, h10, h11, hi1]
    ext ⟨i, p⟩
    simp only [pairVec, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply]
    split_ifs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, b]
      dsimp only [a]
      field_simp
      ring
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b]
      dsimp only [a]
      field_simp
      ring
    · simp
  have hne : V ≠ 0 := by
    intro he
    have hz : (a ^ 6 - 1) • f1 = 0 := by
      funext p
      have h := congrFun he (⟨1, by omega⟩, p)
      simpa [V, pairVec] using h
    have hc : a ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr (α_data ℓ hℓ).2.2.2
    exact hf1 ((smul_eq_zero.mp hz).resolve_left hc)
  exact ⟨W, by rw [hW, hV], by rw [hW]; exact hne⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro ℓ n t hpair h₂ hdim _hfixed
  have hℓ : 4 ≤ ℓ := by omega
  have hn : 3 ≤ n := by omega
  exact ⟨b ℓ, sector_jordan ℓ n h₂ hℓ hn t hdim⟩
