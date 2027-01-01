module
public import Resonant.CompareLevel.Slack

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

include H hm
lemma close (A : Physical.Expansion t) (S : SurfaceSpec.Expansion s)
    (hA : ∀ y ∈ B.D, |RadialCost.potential v B.d W h y| ≤ P.A-1)
    (hl : P.left*h^2 < 1) (hb : P.below*h^2 < P.gap/2)
    (k : ℕ) (hk : min (A.val k) (S.val k) ≤ P.gap/2) :
    |A.val k-S.val k| ≤ (2*P.above B.d+P.below)*h^2 := by
  have he := lower H hm A S k (strict_floor hm S k hA) hl
  have hs : S.val k ≤ P.gap := by
    by_contra! hf
    rw [min_eq_right hf.le] at he
    rcases min_le_iff.mp hk with h|h <;> linarith [P.gap_pos]
  rw [min_eq_left hs] at he
  have hu := upper H hm A S k hs
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (P.above_pos B.d).le (sq_nonneg h),
    mul_nonneg P.below_pos.le (sq_nonneg h)]

omit H hm in
theorem sheet (hv : Calibrated v) (B : Sheet N) (hne : B.D.Nonempty)
    (hu : Reference v B.d B.D U) (hw : Expansion v B.d B.D U W) :
    Compare.Model v B.d B.D U W := by
  obtain ⟨τ⟩ := Outside.collar B.hd
  obtain ⟨P,χ,hP⟩ := ready_strict hv B.hd τ B.label hu hw
  have ht : ∀ a : ℝ, Tendsto (fun h => a*h^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    intro a
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).pow 2).const_mul a
  have hg := half_pos P.gap_pos
  refine ⟨P.gap/2,hg,2*P.above B.d+P.below,
    add_pos (mul_pos two_pos (P.above_pos B.d)) P.below_pos,?_⟩
  filter_upwards [hP,Zoom.smoothN hu.1,(ht P.left).eventually (gt_mem_nhds zero_lt_one),
    (ht P.below).eventually (gt_mem_nhds hg)] with h H hs hl hb
  let t : Setup B.d U h 1 1 := ⟨B.hd,H.1.pos,hs.1.1,
    fun _ _ => contDiffAt_const,fun _ _ => one_pos,one_pos⟩
  obtain ⟨A⟩ := Physical.expansion t
  obtain ⟨e,he,hr⟩ := A.realize
  obtain ⟨V,s,hm⟩ := Effective.dataset hv B hne hu hw H.1.pos
  obtain ⟨S⟩ := SurfaceSpec.expansion s
  rintro (_|k) hi
  · exact (lt_irrefl _ hi).elim
  exact ⟨A.val k,S.val k,A.ordered he (A.ortho_fields hr) k,S.ordered hm k,
    close H.1 hm A S H.2 hl hb k⟩

omit H hm in
theorem model (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) (hne : D.Nonempty)
    (hu : Reference v d D U) (hw : Expansion v d D U W) :
    Compare.Model v d D U W :=
  sheet hv ⟨d,D,hd,hl⟩ hne hu hw

end Corner.CompareLevel
