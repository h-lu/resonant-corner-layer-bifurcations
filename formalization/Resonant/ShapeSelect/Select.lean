module
public import Resonant.ShapeSelect.Project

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

lemma comparison (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hu : PairFrame v (B.Y ρ) (B.levels ρ) h n m u)
    (ho : Compass.Oriented ξ u) (hf : Corner.Orientation.Test ξ f ε)
    (hk : coefficient S γ C ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : cell v (B.Y ρ) h n 0 ≤ γ/4) (hn : n ≠ 0)
    (ha : |a-cell v (B.Y ρ) h n 0| ≤ width A h/2)
    (hT : Flux.Trial v (B.Y ρ) S h 1 a δ f G)
    (hε : 0 < ε) (he : ε ≤ 1/8)
    (ht : Narrow S γ (width A h) ε (Flux.errorFactor (B.Y ρ) * δ)) :
    |B.levels ρ h n m true - B.levels ρ h n m false| ≤ 2*ε ∧ waveNorm (f-u) ≤ 127*ε := by
  have hm := B.smooth (B.inside H.inside)
  have h₁ := hT.pair hT.conjugate B.cal H.ground.potential hm H.valid
    (right_mem_Icc.mpr zero_le_one) (Confinement.independent S hf he)
  have h₂ := hT.residual B.cal H.ground.potential hm H.valid (right_mem_Icc.mpr zero_le_one)
  rw [Rungs.endpoint] at h₁ h₂
  exact ⟨splitting H hk hs hr hb ha h₁ hε (by linarith) ht m,
    hf.stable (Quartic.travel hu) ho he (projection H hu hf.rapid hk hs hr hb hn ha h₂ hε ht)⟩

lemma select (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hu : PairFrame v (B.Y ρ) (B.levels ρ) h n m u)
    (ho : Compass.Oriented (ShapeFrame.seed v n) u)
    (hf : ShapeTrial.Quality B S ρ h n f c F δ) (hF : 0 < F)
    (hk : coefficient S γ C + 2*F ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : PairResolvent.center v ρ h n m ≤ γ/4) (hn : n ≠ 0)
    (hε : 0 < ε) (he : ε ≤ 1/8) (hc : c*δ ≤ ε)
    (ht : Narrow S γ (width A h) ε (Flux.errorFactor (B.Y ρ) * (F*δ))) :
    |B.levels ρ h n m true - B.levels ρ h n m false| ≤ 2*ε ∧ waveNorm (f-u) ≤ 127*ε := by
  obtain ⟨h₀,a,G,ha,hT⟩ := hf
  have h₁ : Corner.Orientation.Test (ShapeFrame.seed v n) f ε :=
    { h₀ with unit := h₀.unit.trans hc, cross := h₀.cross.trans hc }
  refine comparison H hu ho h₁ (by linarith) hs hr ?_ hn ?_ hT hε he ht
  · change -v.a + (h*ρ*n)^2 + (h*((0:ℕ):ℝ))^2 ≤ γ/4
    rw [Nat.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    unfold PairResolvent.center at hb
    linarith only [hb,sq_nonneg (h*m)]
  change |a-(-v.a + (h*ρ*n)^2 + (h*((0:ℕ):ℝ))^2)| ≤ _
  rw [Nat.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,width]
  apply ha.trans
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg h),
    mul_pos H.coefficient_pos (sq_pos_of_pos H.valid.hp),sq_nonneg h]

end Corner.ShapeSelect
