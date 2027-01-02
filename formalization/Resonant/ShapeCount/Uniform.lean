module
public import Resonant.ShapeCount.Exclude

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

lemma upper (B : Block v P) (S : Scale) (γ C : ℝ) :
    ∃ A D : ℝ, 0 < D ∧ SmallBand.threshold (coefficient S γ C + 1) A ≤ D ∧
      ∀ ρ ∈ B.K, ρ⁻¹ ≤ A ∧ ρ⁻¹ ≤ D ∧ ρ ≤ D ∧ Rungs.constant (B.Y ρ) ≤ D := by
  obtain ⟨A,ha,hi⟩ := SmallBand.uniform_inverse B
  obtain ⟨E₁,_,ht⟩ := ShapeSpeed.compact_factor B
  obtain ⟨E₂,hu⟩ := B.compact.exists_bound_of_continuousOn continuousOn_id
  let D := max A (max (SmallBand.threshold (coefficient S γ C + 1) A) (max E₁ E₂))
  have hl : A ≤ D := le_max_left ..
  refine ⟨A,D,ha.trans_le hl,(le_max_left ..).trans (le_max_right ..),fun ρ hr =>
    ⟨hi _ hr,(hi _ hr).trans hl,?_,?_⟩⟩
  · exact (le_abs_self ρ).trans ((hu ρ hr).trans
      ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))
  exact (ht _ hr).trans ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))

lemma near (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioo 0 ε ∧ h^3 ≤ γ/8 ∧ h ≤ 1 := by
  have ht : Tendsto (fun h : ℝ => h^3) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 3)
  filter_upwards [Ioo_mem_nhdsGT he,Ioo_mem_nhdsGT one_pos,
    ht.eventually (ge_mem_nhds (show 0 < γ/8 by positivity))] with h hh hu hp
  exact ⟨hh,hp,hu.2.le⟩

theorem count (H : ShapeSpeed.Uniform B K S γ C C ε)
    (G : Rungs.Ground v S γ) (hc : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, ∀ m : ℕ, ∃ p ≤ 2,
      CCount v (B.Y ρ) h m (Icc (-(h^3)) (h^3)) p := by
  obtain ⟨k,E₀,_,he⟩ := ShapePotential.tested H.inside H.compact G.potential
  obtain ⟨A,D,hd,hc',hu⟩ := upper B S γ C
  filter_upwards [he,exclude v S γ hc hd E₀ k,near G.pos H.interval.positive]
    with h hf hx hh ρ hr m
  have ht := H.point _ hr _ hh.1
  obtain ⟨hA,hi,hρ,hD⟩ := hu _ ht.inside
  rcases SmallBand.alternative ht hh.2.1 hh.2.2 hA m with ok|⟨hb,ht'⟩
  · exact ok
  have hh' : SmallEnergy.Close v S (B.Y ρ) h m γ C D :=
    ⟨ht.toComparison,hh.2.2,hd,hi,hρ,hb.trans (mul_le_mul_of_nonneg_right hc' (sq_nonneg h))⟩
  exact (hx _ _ hh' (B.smooth (B.inside ht.inside)) hD (hf ρ hr).1 ht').elim

theorem law (H : ShapeSpeed.Uniform B K S γ C C ε)
    (G : Rungs.Ground v S γ) (hc : 0 < C) (hd : c ≤ γ/8) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K,
      LevelLaw v (B.Y ρ) (B.levels ρ) c (ShapeSpeed.majorant v S γ C C) h := by
  filter_upwards [count H G hc,near G.pos H.interval.positive] with h ht hh ρ hr
  exact ⟨(H.point _ hr _ hh.1).ordered,fun m _ => ht ρ hr m,fun _ _ => H.level hd hr hh.1⟩

end Corner.ShapeCount
