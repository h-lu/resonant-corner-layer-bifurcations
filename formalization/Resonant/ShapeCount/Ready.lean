module
public import Resonant.ShapeCount.Uniform

@[expose] public noncomputable section
namespace Corner.ShapeCount
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}


open AngularTest (Sample)
open SmallEnergy (Close State)
variable {A E₀ : ℝ} {d : ℝ → ℂ}

structure Ready (B : Block v P) (K : Set ℝ) (S : Scale) (γ C ε : ℝ) : Prop
    extends ShapeSpeed.Uniform B K S γ C C ε where
  ground : Rungs.Ground v S γ
  pos : 0 < C
  law : ∀ c ≤ γ/8, ∀ ρ ∈ K, ∀ h ∈ Ioo 0 ε,
    LevelLaw v (B.Y ρ) (B.levels ρ) c (ShapeSpeed.majorant v S γ C C) h

lemma Ready.shrink (H : Ready B K S γ C ε) (hd : 0 < δ) (he : δ ≤ ε) :
    Ready B K S γ C δ := by
  have hi : Ioo 0 δ ⊆ Ioo 0 ε := Ioo_subset_Ioo le_rfl he
  exact ⟨⟨H.compact,H.inside,⟨hd,fun ρ hr h hh => H.interval.regular ρ hr h (hi hh)⟩,
    fun ρ hr h hh => H.point ρ hr h (hi hh)⟩,H.ground,H.pos,
    fun c hc ρ hr h hh => H.law c hc ρ hr h (hi hh)⟩

theorem ready (hk : K ⊆ interior B.K) (hc : IsCompact K) (G : Rungs.Ground v S γ) :
    ∃ C ε, Ready B K S γ C ε := by
  obtain ⟨C,hC,ε,H⟩ := ShapePotential.uniform hk hc G
  obtain ⟨δ,hd,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (count H G hC)
  let e := min ε δ
  have h₁ : Ioo 0 e ⊆ Ioo 0 ε := Ioo_subset_Ioo le_rfl (min_le_left ..)
  have h₂ : Ioo 0 e ⊆ Ioo 0 δ := Ioo_subset_Ioo le_rfl (min_le_right ..)
  refine ⟨C,e,⟨hc,hk,⟨lt_min H.interval.positive hd,fun ρ hr h hh =>
    H.interval.regular ρ hr h (h₁ hh)⟩,fun ρ hr h hh => H.point ρ hr h (h₁ hh)⟩,G,hC,?_⟩
  intro c h₀ ρ hr h hh
  exact ⟨(H.point _ hr _ (h₁ hh)).ordered,fun m _ => hb (h₂ hh) ρ hr m,
    fun _ _ => H.level h₀ hr (h₁ hh)⟩

theorem levels (hk : K ⊆ interior B.K) (hc : IsCompact K) :
    ∃ S γ C ε, Ready B K S γ C ε := by
  obtain ⟨S,hs⟩ := Meridian.scale B.cal.lower
  obtain ⟨γ,hg⟩ := Rungs.ground B.cal hs
  exact ⟨S,γ,ready hk hc hg⟩

end Corner.ShapeCount
