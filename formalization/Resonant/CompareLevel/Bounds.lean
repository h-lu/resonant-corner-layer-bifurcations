module
public import Resonant.CompareLevel.Span

@[expose] public noncomputable section
namespace Corner.CompareLevel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TubeCost (Ready Params)
open TangentCost (trial)
open RayForm (amplitude)
variable {P : Params} {U : Family N} {τ : Collar B.d}
  {u₁ u₂ : Space B.hd} {k : ℕ}
variable {s : SurfaceSpec.DataSet B (h^2) V 1} {t : Setup B.d U h 1 1}
  (H : Ready P v τ B.D U W χ h) (hm : SurfaceSpec.Matches s v W h)

variable (A : Physical.Expansion t) (S : SurfaceSpec.Expansion s)

include H hm
lemma upper (k : ℕ) (hk : S.val k ≤ P.gap) :
    A.val k ≤ S.val k + (2*P.above B.d)*h^2 := by
  let e := S.val k + (2*P.above B.d)*h^2
  apply (A.minmax k).2
  change ∃ F : Submodule ℝ (Space B.hd), k+1 ≤ Module.finrank ℝ F ∧
    ∀ u ∈ F, (1:Line) h * t.Q u u ≤ e * ‖t.K u‖^2
  refine transfer (compatible_lift v B τ χ h) _ (independent S.ortho k)
    (fun i => from_surface S H.cal τ H.cut i) (surface_span S k) ?_
  intro ξ u hx he
  obtain ⟨hn,hu⟩ := above H hm t hx ⟨floor H hm S k,hk⟩
  constructor
  · rw [Pi.one_apply,one_mul]
    have hp := P.right_pos B.d
    have hg := P.above_pos B.d
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+P.right B.d*h^2 by positivity)
      (sub_nonpos.mpr he)
    have h₂ := mul_le_mul_of_nonneg_left hn (show 0 ≤ P.above B.d*h^2 by positivity)
    unfold e
    linarith only [h₁,h₂,hu]
  intro hz
  rw [hz,map_zero,norm_zero] at hn
  have ht : ‖s.K ξ‖ = 0 := by nlinarith [norm_nonneg (s.K ξ)]
  exact s.inj ((norm_eq_zero.mp ht).trans (map_zero _).symm)

lemma lower (k : ℕ) (hs : -P.A < S.val k) (hh : P.left*h^2 < 1) :
    min (S.val k) P.gap ≤ A.val k + P.below*h^2 := by
  let l := min (S.val k) P.gap
  have hl : l ∈ Icc (-P.A) P.gap :=
    ⟨le_min (floor H hm S k) ((neg_nonpos.mpr P.ha.le).trans P.gap_pos.le),min_le_right ..⟩
  by_contra! he
  let b := A.val k + P.below*h^2
  have hb : b < l := he
  let r := 1-P.left*h^2
  have hr : 0 < r := sub_pos.mpr hh
  have hl' : -P.A < l := lt_min hs ((neg_lt_zero.mpr P.ha).trans P.gap_pos)
  obtain ⟨w,hb',hw⟩ := exists_between (max_lt hb hl')
  have hbw := (le_max_left ..).trans_lt hb'
  have hw' : w ∈ Icc (-P.A) P.gap :=
    ⟨(le_max_right ..).trans hb'.le,hw.le.trans hl.2⟩
  have he' : S.val k ≤ w := by
    apply (S.minmax k).2
    refine transfer (compatible_down v H.cal B H.cut H.pos) _ (independent A.ortho k)
      (fun i => from_physical A H.cal H.cut i) (physical_span A k) ?_
    intro u ξ hx hu
    have hv := below H hm t hx hw'
    have hn : r*(s.Q ξ ξ-w*‖s.K ξ‖^2) ≤ (b-w)*‖t.K u‖^2 := by
      unfold b r
      linarith only [hu,hv]
    constructor
    · exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
        (hn.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbw.le) (sq_nonneg _))) hr)
    intro hz
    rw [hz,map_zero,map_zero,norm_zero] at hn
    by_contra h
    have hp := norm_pos_iff.mpr (show t.K u ≠ 0 from
      fun h' => h (t.K_inj (h'.trans (map_zero _).symm)))
    have hf := mul_neg_of_neg_of_pos (sub_neg.mpr hbw) (sq_pos_of_pos hp)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_apply,sub_self] at hn
    exact hf.not_ge hn
  exact hw.not_ge ((min_le_left ..).trans he')

end Corner.CompareLevel
