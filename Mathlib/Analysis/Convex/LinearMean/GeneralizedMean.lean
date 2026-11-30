/-
Copyright (c) 2026 Tian Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tian Chen
-/
module

public import Mathlib.Analysis.Convex.LinearMean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!

# Generalized means

-/

public section

variable {E R : Type*}

namespace LinearMean

section Defs

variable [Semiring R] [PartialOrder R] [IsOrderedAddMonoid R]

def GeneralizedMean (M : LinearMean E R) (ψ ψ' : R → R) (f : E → R) := ψ' (M (ψ ∘ f))

end Defs

namespace GeneralizedMean

variable (M : LinearMean E ℝ) {ψ ψ' χ χ' : ℝ → ℝ} {g : E → ℝ} (s : Set ℝ)

open Set

theorem le_of_monotoneOn
    (hψs_convex : Convex ℝ (ψ '' s))
    (hψs_closed : IsClosed (ψ '' s))
    (hχs_convex : Convex ℝ (χ '' s))
    (hχs_closed : IsClosed (χ '' s))
    (hg : ∀ x, g x ∈ s)
    (hψ : s.LeftInvOn ψ' ψ)
    (hχ : s.LeftInvOn χ' χ)
    (hχ' : MonotoneOn χ' (χ '' s))
    (h_convex : ConvexOn ℝ (ψ '' s) (χ ∘ ψ'))
    (h_cont : ContinuousOn (χ ∘ ψ') (ψ '' s))
    (hψg : ψ ∘ g ∈ M.L) (hχg : χ ∘ g ∈ M.L) :
    M.GeneralizedMean ψ ψ' g ≤ M.GeneralizedMean χ χ' g := by
  have h : (χ ∘ ψ') ∘ ψ ∘ g = χ ∘ g := by ext x; simp [hψ.eq (hg x)]
  have := M.map_mean_le (s := ψ '' s) hψs_closed h_convex h_cont hψg
    (by grind) (by rwa [h])
  rw [h] at this
  have hψ'Ms: ψ' (M (ψ ∘ g)) ∈ s := by
    rw [← hψ.image_image]
    apply mem_image_of_mem
    exact M.mem_convex hψs_closed hψs_convex hψg (by grind)
  have := hχ' (mem_image_of_mem _ hψ'Ms) (M.mem_convex hχs_closed hχs_convex hχg (by grind)) this
  rwa [hχ.eq hψ'Ms] at this

theorem le_of_monotoneOn' (hM : M.ConegligiblyInvariant) [M.conegligible.NeBot]
    (hψs_convex : Convex ℝ (ψ '' s))
    (hχs_convex : Convex ℝ (χ '' s))
    (hg : ∀ᶠ x in M.conegligible, g x ∈ s)
    (hψ : s.LeftInvOn ψ' ψ)
    (hχ : s.LeftInvOn χ' χ)
    (hχ' : MonotoneOn χ' (χ '' s))
    (h_convex : ConvexOn ℝ (ψ '' s) (χ ∘ ψ'))
    (hψg : ψ ∘ g ∈ M.L) (hχg : χ ∘ g ∈ M.L) :
    M.GeneralizedMean ψ ψ' g ≤ M.GeneralizedMean χ χ' g := by
  have h : (χ ∘ ψ') ∘ ψ ∘ g =ᶠ[M.conegligible] χ ∘ g := by
    filter_upwards [hg] with x
    intro hx
    simp [hψ.eq hx]
  have := hM.map_mean_le (s := ψ '' s) h_convex hψg
    (hg.mono <| by grind) (hM.mem_L hχg h.symm)
  rw [← hM.apply_M_eq hχg h.symm] at this
  have hψ'Ms: ψ' (M (ψ ∘ g)) ∈ s := by
    rw [← hψ.image_image]
    apply mem_image_of_mem
    exact hM.mem_convex hψs_convex hψg (hg.mono <| by grind)
  have := hχ' (mem_image_of_mem _ hψ'Ms)
    (hM.mem_convex hχs_convex hχg (hg.mono <| by grind)) this
  rwa [hχ.eq hψ'Ms] at this

theorem le_of_antitoneOn' (hM : M.ConegligiblyInvariant) [M.conegligible.NeBot]
    (hψs_convex : Convex ℝ (ψ '' s))
    (hχs_convex : Convex ℝ (χ '' s))
    (hg : ∀ᶠ x in M.conegligible, g x ∈ s)
    (hψ : s.LeftInvOn ψ' ψ)
    (hχ : s.LeftInvOn χ' χ)
    (hχ' : AntitoneOn χ' (χ '' s))
    (h_concave : ConcaveOn ℝ (ψ '' s) (χ ∘ ψ'))
    (hψg : ψ ∘ g ∈ M.L) (hχg : χ ∘ g ∈ M.L) :
    M.GeneralizedMean ψ ψ' g ≤ M.GeneralizedMean χ χ' g := by
  have h : (-χ ∘ ψ') ∘ ψ ∘ g =ᶠ[M.conegligible] -χ ∘ g := by
    filter_upwards [hg] with x
    intro hx
    simp [hψ.eq hx]
  have := hM.map_mean_le (s := ψ '' s) h_concave.neg hψg
    (hg.mono <| by grind) (hM.mem_L (M.neg_mem hχg) h.symm)
  rw [← hM.apply_M_eq (M.neg_mem hχg) h.symm, M.map_neg hχg] at this
  simp only [Pi.neg_apply, Function.comp_apply, neg_le_neg_iff] at this
  have hψ'Ms: ψ' (M (ψ ∘ g)) ∈ s := by
    rw [← hψ.image_image]
    apply mem_image_of_mem
    exact hM.mem_convex hψs_convex hψg (hg.mono <| by grind)
  have := hχ' (hM.mem_convex hχs_convex hχg (hg.mono <| by grind)) (mem_image_of_mem _ hψ'Ms) this
  rwa [hχ.eq hψ'Ms] at this

end GeneralizedMean

section PowerMean

variable {ι : Type*}

open Set Finset Real

noncomputable def PowerMean.pow (r : ℝ) := if r = 0 then log else (· ^ r)
noncomputable def PowerMean.powInv (r : ℝ) := if r = 0 then exp else (· ^ r⁻¹)

noncomputable def PowerMean (M : LinearMean ι ℝ) (r : ℝ) (f : ι → ℝ) :=
  M.GeneralizedMean (PowerMean.pow r) (PowerMean.powInv r) f

namespace PowerMean

private lemma pow_leftInvOn (r : ℝ) : LeftInvOn (powInv r) (pow r) (Set.Ioi 0) := by
  intro h hx
  unfold pow powInv
  split_ifs with hr
  · rwa [exp_log]
  · simp only
    rw [rpow_rpow_inv hx.le hr]

private lemma image_pow {r} (hr : r ≠ 0) : pow r '' Set.Ioi 0 = Set.Ioi 0 := by
  unfold pow
  rw [ite_eq_right hr]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    apply rpow_pos_of_pos hy
  · intro hx
    exact ⟨x ^ r⁻¹, rpow_pos_of_pos hx _, rpow_inv_rpow hx.le hr⟩

private lemma image_log : log '' Set.Ioi 0 = Set.univ := by
  ext x
  constructor
  · simp
  · intro
    exact ⟨exp x, exp_pos _, log_exp _⟩

private lemma image_pow₀ {r} (hr : r = 0) : pow r '' Set.Ioi 0 = Set.univ := by
  unfold pow
  rw [ite_eq_left hr, image_log]

private lemma image_pow_convex {r} : Convex ℝ (pow r '' Set.Ioi 0) := by
  by_cases hr : r = 0
  · rw [image_pow₀ hr]
    exact convex_univ
  · rw [image_pow hr]
    exact convex_Ioi 0

private lemma powInv_monotoneOn {r} (hr : 0 ≤ r) : MonotoneOn (powInv r) (pow r '' Set.Ioi 0) := by
  unfold powInv
  by_cases hr : r = 0
  · rw [image_pow₀ hr, ite_eq_left hr, monotoneOn_univ]
    exact exp_monotone
  · rw [image_pow hr, ite_eq_right hr]
    intro a ha b hb hab
    apply rpow_le_rpow ha.le hab
    rwa [inv_nonneg]

private lemma powInv_antitoneOn {r} (hr : r < 0) : AntitoneOn (powInv r) (pow r '' Set.Ioi 0) := by
  unfold powInv
  rw [image_pow hr.ne, ite_eq_right hr.ne]
  intro a ha b hb hab
  rwa [rpow_le_rpow_iff_of_neg hb ha (inv_lt_zero.2 hr)]

private theorem strictConvexOn_rpow_of_neg {p : ℝ} (hp : p < 0) :
    StrictConvexOn ℝ (Set.Ioi 0) fun x : ℝ ↦ x ^ p := by
  apply strictConvexOn_of_slope_strict_mono_adjacent (convex_Ioi 0)
  intro x y z (hx : 0 < x) (hz : 0 < z) hxy hyz
  have hy := hx.trans hxy
  have h1p : 1 < 1 - p := by rwa [lt_sub_comm, sub_self]
  trans p * y ^ (p - 1)
  · have hyx : 0 < y - x := by rwa [sub_pos]
    rw [← add_sub_cancel 1 p, rpow_add hy, rpow_one, rpow_add hx, rpow_one, div_lt_iff₀ hyx]
    have := one_add_mul_self_lt_rpow_one_add (s := y / x - 1) (by field_simp; grind)
      (sub_ne_zero_of_ne (div_ne_one_of_ne hxy.ne')) h1p
    rw [add_sub_cancel, ← inv_div, ← rpow_neg_eq_inv_rpow, div_rpow hx.le hy.le, neg_sub] at this
    field_simp at this
    grind
  · have hzy : 0 < z - y := by rwa [sub_pos]
    rw [← add_sub_cancel 1 p, rpow_add hy, rpow_one, rpow_add hz, rpow_one, lt_div_iff₀ hzy]
    have := one_add_mul_self_lt_rpow_one_add (s := y / z - 1) (by field_simp; grind)
      (sub_ne_zero_of_ne (div_ne_one_of_ne hyz.ne)) h1p
    rw [add_sub_cancel, ← inv_div, ← rpow_neg_eq_inv_rpow, div_rpow hz.le hy.le, neg_sub] at this
    field_simp at this
    grind

private theorem convexOn_rpow_of_neg {p : ℝ} (hp : p ≤ 0) :
    ConvexOn ℝ (Set.Ioi 0) fun x : ℝ ↦ x ^ p := by
  rcases eq_or_lt_of_le hp with (rfl | hp)
  · simpa using! convexOn_const 1 (convex_Ioi 0)
  exact (strictConvexOn_rpow_of_neg hp).convexOn

private lemma powInv_convexOn {r s} (hs : 0 ≤ s) (hrs : r ≤ s) :
    ConvexOn ℝ (pow r '' Set.Ioi 0) (pow s ∘ powInv r) := by
  unfold powInv
  by_cases hr : r = 0
  · rw [image_pow₀ hr, ite_eq_left hr]
    unfold pow
    by_cases hs' : s = 0
    · rw [ite_eq_left hs', log_comp_exp]
      exact convexOn_id convex_univ
    · rw [ite_eq_right hs']
      change ConvexOn ℝ Set.univ (fun x ↦ exp x ^ s)
      simp_rw [← exp_mul, mul_comm]
      change ConvexOn ℝ Set.univ (exp ∘ (s • ·))
      apply ConvexOn.comp
      · apply convexOn_exp.subset (subset_univ _)
        rw [image_univ, Set.range_smul, range_id', smul_set_univ₀ hs']
        exact convex_univ
      · exact LinearMap.lsmul ℝ ℝ s |>.convexOn convex_univ
      · apply exp_monotone.monotoneOn
  · rw [image_pow hr, ite_eq_right hr]
    unfold pow
    by_cases hs' : s = 0
    · rw [ite_eq_left hs'] at ⊢
      rw [hs'] at hrs
      refine ConvexOn.congr ?_ <| show EqOn ((fun x ↦ -r⁻¹ • -x) ∘ log) _ _ by
        intro x hx
        simp [log_rpow hx]
      apply ConvexOn.comp_concaveOn
      · apply ConvexOn.smul
        · rwa [neg_nonneg, inv_nonpos]
        · apply ConcaveOn.neg
          apply concaveOn_id
          rw [image_log]
          exact convex_univ
      · apply strictConcaveOn_log_Ioi.concaveOn
      · apply Antitone.antitoneOn
        apply (Monotone.neg monotone_id).const_mul
        · rwa [neg_nonneg, inv_nonpos]
    · rw [ite_eq_right hs']
      refine ConvexOn.congr ?_ <| show EqOn (· ^ (r⁻¹ * s)) _ _ by
        intro x hx
        simp [rpow_mul hx.le]
      rcases lt_or_gt_of_ne hr with hr | hr
      · exact convexOn_rpow_of_neg <| mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hr.le) hs
      · refine (convexOn_rpow ?_).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
        rwa [one_le_inv_mul₀ hr]

private lemma powInv_concaveOn {r s} (hs : s < 0) (hrs : r ≤ s) :
    ConcaveOn ℝ (pow r '' Set.Ioi 0) (pow s ∘ powInv r) := by
  have hr := hrs.trans_lt hs
  rw [image_pow hr.ne]
  unfold pow powInv
  rw [ite_eq_right hs.ne, ite_eq_right hr.ne]
  refine ConcaveOn.congr ?_ <| show EqOn (· ^ (r⁻¹ * s)) _ _ by
    intro x hx
    simp [rpow_mul hx.le]
  refine (concaveOn_rpow ?_ ?_).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hr.le) hs.le
  · rwa [inv_mul_eq_div, div_le_iff_of_neg hr, one_mul]

theorem mono (M : LinearMean ι ℝ) (hM : M.ConegligiblyInvariant) [M.conegligible.NeBot]
    {r s : ℝ} (hrs : r ≤ s) {f : ι → ℝ} (hf : ∀ᶠ (x : ι) in M.conegligible, 0 < f x)
    (hrf : pow r ∘ f ∈ M.L) (hsf : pow s ∘ f ∈ M.L) :
    M.PowerMean r f ≤ M.PowerMean s f := by
  rcases le_or_gt 0 s with hs | hs
  · exact GeneralizedMean.le_of_monotoneOn' M (Ioi 0) hM image_pow_convex image_pow_convex hf
      (fun x hx ↦ pow_leftInvOn _ hx) (fun x hx ↦ pow_leftInvOn _ hx) (powInv_monotoneOn hs)
      (powInv_convexOn hs hrs) hrf hsf
  · exact GeneralizedMean.le_of_antitoneOn' M (Ioi 0) hM image_pow_convex image_pow_convex hf
      (fun x hx ↦ pow_leftInvOn _ hx) (fun x hx ↦ pow_leftInvOn _ hx) (powInv_antitoneOn hs)
      (powInv_concaveOn hs hrs) hrf hsf

end PowerMean

end PowerMean

end LinearMean
