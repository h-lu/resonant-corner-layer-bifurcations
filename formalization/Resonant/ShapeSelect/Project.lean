module
public import Resonant.ShapeSelect.Wide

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

open Quartic

lemma modes (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (R : Resolution ((H.valid.bound S).problem 0)) (m : ℕ) :
    ∃ b : ℕ → Wave, (∀ i, Rep (Meridian.unit • R.basis i) (b i)) ∧
      ∀ n σ, CMode v (B.Y ρ) h m (B.levels ρ h n m σ) (b (ix n σ)) := by
  let P₀ := H.valid.bound S
  let T := Azimuth.translate (P := P₀) R m
  have hm := marks H.ground.potential P₀ T (L := B.levels ρ) (fun k => H.ordered k m)
  choose b hb hr using (P₀.data H.ground.potential m).entry T (Orbit.regular P₀ m)
  refine ⟨b,hr,fun n σ => ?_⟩
  rw [← hm]
  exact hb _

def Narrow (S : Scale) (γ r ε δ : ℝ) :=
  16 * δ^2 * (1+(cap S γ+1)) < ((r/2)*ε)^2 * (period/2)

lemma projection (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hu : PairFrame v (B.Y ρ) (B.levels ρ) h n m u) (hf : rapidWave f)
    (hk : coefficient S γ C ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : cell v (B.Y ρ) h n 0 ≤ γ/4) (hn : n ≠ 0)
    (ha : |a-cell v (B.Y ρ) h n 0| ≤ width A h/2)
    (he : Corner.Duo.Residual (B.Y ρ) h ((H.valid.bound S).problem 0).T a δ (Meridian.lift S hf))
    (hε : 0 < ε) (ht : Narrow S γ (width A h) ε δ) :
    waveNorm (Quartic.project u (star u) f) ≤ ε := by
  obtain ⟨R⟩ := resolve ((H.valid.bound S).problem 0)
  have hc := Confinement.move (cluster H R hk hs hr hb) ha
  obtain ⟨b,hr',h⟩ := modes H R m
  have h₁ := h n false
  have h₂ := h n true
  have hF : Quartic.Duo (b (ix n false)) (b (ix n true)) :=
    ⟨h₁.1,h₂.1,h₁.2.1,h₂.2.1,orth_fields R.basis hr' _ _ (ShapePair.diff hn)⟩
  have ho := Confinement.outside hc (travel hu) hF (covering hu h₁) (covering hu h₂)
    (hr' _) (hr' _) hf
  exact Confinement.small hc he ((travel hu).project hf).1 ho hε ht

lemma splitting (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hk : coefficient S γ C ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : cell v (B.Y ρ) h n 0 ≤ γ/4)
    (ha : |a-cell v (B.Y ρ) h n 0| ≤ width A h/2)
    (hp : Corner.Duo.Pair (B.Y ρ) h ((H.valid.bound S).problem 0).T a (period/2) δ)
    (hε : 0 < ε) (hl : ε < 1) (ht : Narrow S γ (width A h) ε δ) (m : ℕ) :
    |B.levels ρ h n m true - B.levels ρ h n m false| ≤ 2*ε := by
  obtain ⟨R⟩ := resolve ((H.valid.bound S).problem 0)
  have hc := Confinement.move (cluster H R hk hs hr hb) ha
  obtain ⟨h₁,h₂⟩ := Confinement.locate hc hp (mul_pos hc.pos hε)
    (mul_lt_of_lt_one_right hc.pos hl) ht
  have hm := marks H.ground.potential (H.valid.bound S) R (L := B.levels ρ)
    (fun k => H.ordered k 0)
  rw [hm] at h₁ h₂
  have hs' := (B.exact_levels H.valid).shift n m 0
  exact abs_le.mpr (by
    constructor <;> linarith only [hs' false,hs' true,abs_le.mp h₁,abs_le.mp h₂,
      mul_le_of_le_one_left hε.le hc.short])

end Corner.ShapeSelect
