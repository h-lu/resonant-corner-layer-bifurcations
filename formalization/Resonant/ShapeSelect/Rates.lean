module
public import Resonant.ShapeSelect.Select

@[expose] public noncomputable section
namespace Corner.ShapeSelect
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip GroundBand Rayleigh ShapePair Rungs
open Passage (ix)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ A D F : ℝ} {l m n j i : ℕ}
  {u f w e g ξ : Wave} {B : Block v P} {G : Axis → Wave}
  {Q : Problem S} {R : Resolution Q} {L : Levels}
open ShapeZone (Zone step)
open ShapeCount (Ready)
variable {ι : Type} {T : Away.Regime ι} {d : ι → ℝ} {N O : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}

def length (j : ℕ) := 3*j+12

lemma scaled (hh : 0 < h) (ht : 0 < t) (hb : t ≤ D*h^(1/3:ℝ)) (j : ℕ) :
    t^length j ≤ D^length j * h^(j+4) := by
  refine (pow_le_pow_left₀ ht.le hb (length j)).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hh.le,
    show (1/3:ℝ) * (length j:ℝ) = ((j+4:ℕ):ℝ) by unfold length; push_cast; ring,
    Real.rpow_natCast]

lemma small (H : Ready B K S γ C ε) (J : Zone v K γ d T N O) (j : ℕ) :
    ∀ᶠ i in T.l, step (d i) (N i)^length j ≤ T.h i^(j+3) := by
  obtain ⟨D,_,hb⟩ := J.step_bound H
  have ht : Tendsto (fun i => D^length j * T.h i) T.l (𝓝 0) := by
    simpa using T.zero.const_mul (D^length j)
  filter_upwards [hb,ht.eventually (ge_mem_nhds one_pos),J.pos H,T.pos,J.nonzero]
    with i hi hu hp hh hn
  apply (scaled hh (ShapeZone.step_pos hp hn) hi j).trans
  rw [pow_succ' _ (j+3),← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hh.le _) hu

lemma factor (B : Block v P) : ∃ D > 0, ∀ ρ ∈ B.K,
    0 < Flux.errorFactor (B.Y ρ) ∧ Flux.errorFactor (B.Y ρ) ≤ D := by
  obtain ⟨D,hD,h⟩ := ShapeSpeed.compact_factor B
  have hp := Flux.base_pos
  refine ⟨Flux.baseSize * (1+3*D),by positivity,fun ρ hr =>
    ⟨Flux.factor_pos (B.smooth (B.inside hr)),?_⟩⟩
  exact mul_le_mul_of_nonneg_left (by linarith [h _ hr]) hp.le

lemma fit (hγ : 0 < γ) (hA : 0 < A) (hF : 0 < F) (hD : 0 < D) (S : Scale) (j : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ κ, 0 < κ → κ ≤ D → ∀ δ, 0 ≤ δ → δ ≤ h^(j+3) →
      Narrow S γ (width A h) (h^j) (κ*(F*δ)) := by
  have hp := Meridian.positive
  let W := (1+(cap S γ+1))
  have hw : 0 < W := by unfold W cap; positivity
  have ht : Tendsto (fun h => 16*(D*F*h)^2*W) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((((Azimuth.small.const_mul (D*F)).pow 2).const_mul 16).mul_const W)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds
    (show (0:ℝ) < ((A+1)/2)^2*(period/2) by positivity))] with h hh he κ hk hu δ hd hb
  have hh' : 0 < h := hh
  have h₁ : κ*(F*δ) ≤ D*(F*h^(j+3)) := by gcongr
  have h₂ := mul_lt_mul_of_pos_right he (show 0 < (h^j*h^2)^2 by positivity)
  unfold Narrow width
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num)) hw.le) ?_
  convert h₂ using 1 <;> ring

end Corner.ShapeSelect
