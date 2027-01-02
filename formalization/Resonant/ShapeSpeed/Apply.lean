module
public import Resonant.ShapeSpeed.Uniform
public import Resonant.GroundForm.Assembly

@[expose] public noncomputable section
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

open GroundForm

def TestedBlock (B : Block v P) (K : Set ℝ) (S : Scale) :=
  ∃ k : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K,
    Estimates h C k (Strip.correction S (B.Y ρ) h) ∧
    ∀ σ, Estimates h C k (rate B S σ (ρ,h))

lemma compact_factor (B : Block v P) :
    ∃ D > 0, ∀ ρ ∈ B.K, Rungs.constant (B.Y ρ) ≤ D := by
  have he (ρ : ℝ) (hr : ρ ∈ B.K) : 0 < min 1 ρ :=
    lt_min one_pos (B.smooth (B.inside hr)).1
  have hc : ContinuousOn (fun x : ℝ => (min 1 x)⁻¹) B.K :=
    (show Continuous (fun x : ℝ => min 1 x) by fun_prop).continuousOn.inv₀ fun x hx => (he x hx).ne'
  obtain ⟨D,hD⟩ := B.compact.exists_bound_of_continuousOn hc
  exact ⟨|D|+1,by positivity,fun x hx =>
    (le_abs_self _).trans ((hD x hx).trans ((le_abs_self _).trans (by linarith)))⟩

lemma controls (G : Rungs.Ground v S γ) (hk : K ⊆ interior B.K) (H : TestedBlock B K S) :
    ∃ D > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ K, Control B S (ρ,h) γ D D := by
  obtain ⟨k,C,hC,hE⟩ := H
  obtain ⟨A,hA,ha⟩ := compact_factor B
  let D := GroundForm.total S C A k
  have hd : 0 < D := total_pos S hC hA k
  have ht : Tendsto (fun h => loss D (margin S γ) * h^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).pow 2).const_mul (loss D (margin S γ)))
  refine ⟨D,hd,?_⟩
  have hg := margin_pos G
  filter_upwards [B.open_at,hE,(tiny C A k).eventually (ge_mem_nhds (lt_min hd hg)),
    ht.eventually (ge_mem_nhds zero_lt_one),self_mem_nhdsWithin] with h ho he hb ht' hh ρ hr
  obtain ⟨hp,hq⟩ := he ρ hr
  have hu := ho ρ (hk hr)
  have hl := interior_subset (hk hr)
  have hm := B.smooth (B.inside hl)
  have hf := ha ρ hl
  obtain ⟨hx,hy⟩ := le_min_iff.mp hb
  exact ⟨⟨G,hu.self_of_nhds.toValid,relative_patch hm (le_of_lt hh) hf hp hg.le hy,
    hp.compressed B.cal G hm (le_of_lt hh) hf hx,ht'⟩,hu,hl,
    fun σ => (hq σ).compressed B.cal G hm (le_of_lt hh) hf hx⟩

theorem apply_tests (G : Rungs.Ground v S γ) (hc : IsCompact K)
    (hk : K ⊆ interior B.K) (H : TestedBlock B K S) :
    ∃ D > 0, ∃ ε, Uniform B K S γ D D ε := by
  obtain ⟨D,hD,he⟩ := controls G hk H
  obtain ⟨ε,hε,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨δ,J⟩ := B.interval
  exact ⟨D,hD,min ε δ,hc,hk,⟨lt_min hε J.positive,fun ρ hr h hh =>
    J.regular ρ hr h ⟨hh.1,lt_of_lt_of_le hh.2 (min_le_right ..)⟩⟩,fun ρ hr h hh =>
      hb (show h ∈ Ioo 0 ε from ⟨hh.1,lt_of_lt_of_le hh.2 (min_le_left ..)⟩) ρ hr⟩

end Corner.ShapeSpeed
