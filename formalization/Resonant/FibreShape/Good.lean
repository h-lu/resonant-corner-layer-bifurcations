module
public import Resonant.FibreShape.Exclusion
public import Resonant.FibreShape.Height
public import Resonant.SpinDone.Shapes

@[expose] public noncomputable section
namespace Corner.FibreShape
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeAngle ShapeODE ShapeTaylor
open FibreGauge (Warp)
variable {v : Normal} {P : Revolution} {K : Set ℝ} {ρ x t z : ℝ}
  {p : Plane} {F : Profile} {B : ShapeStrip.AxialBlock v P} {j n : ℕ}

open ShapeStrip (AxialBlock)
open ShapeFrame (axial_waves)
variable {S : ℕ → Profile}

def heights (P : Revolution) (ρ : ℝ) := Set.range (fun t => P.γ ρ t 1)

theorem common_gain (hf : TorusFamily P) (hp : Positive P) (hi : K ⊆ P.I) (hk : IsCompact K)
    (j : ℕ) : ∃ W : Warp, ∀ ρ ∈ K, FibreGauge.Agrees j (heights P ρ) W := by
  let f : ℝ × ℝ → ℝ := fun q => P.γ q.1 q.2 1
  let T := K ×ˢ Icc 0 period
  have he : ContinuousOn f T := fun q hq =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.continuousAt.comp
      ((hf.2.2.2.1 q.1 (hi hq.1)).2 q.2).continuousAt).continuousWithinAt
  have ht : f '' T ⊆ Ioi 0 := by
    rintro _ ⟨q,hq,rfl⟩
    exact hp _ (hi hq.1) _
  obtain ⟨W,hW⟩ := FibreGauge.extend j ((hk.prod isCompact_Icc).image_of_continuousOn he) ht
  refine ⟨W,fun ρ hr t hx => hW t ?_⟩
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,hy,heq⟩ := (hf.2.2.2.1 ρ (hi hr)).1.exists_mem_Ico₀ Meridian.positive x
  exact ⟨(ρ,y),⟨hr,Ico_subset_Icc_self hy⟩,congrArg (fun u : E 2 => u 1) heq.symm⟩

def Good (v : Normal) (P : Revolution) (S : ℕ → Profile) (j : ℕ) (ρ : ℝ) :=
  ρ ∈ P.I ∧ ∃ B : AxialBlock v P, B.profile = S ∧ ρ ∈ interior B.K ∧
    SeparateDegrees v (B.Y ρ) ∧ ∃ W : Warp, FibreGauge.Agrees j (heights P ρ) W ∧
      @BlockDegree.AxialEnough W v (B.Y ρ)

theorem patch (hv : Calibrated v) (hf : TorusFamily P) (hp : Positive P)
    (hs : ShapeDefect.AxialProfiles v P S) (hi : ShapeInterval P.I K) (j : ℕ) :
    ∀ᵐ ρ ∂volume, ρ ∈ K → Good v P S j ρ := by
  obtain ⟨I,hI,hk,hi'⟩ := exists_compact_between (ShapeExpansion.interval_compact hi) hf.1 hi.1
  obtain ⟨θ,α,h₀⟩ := ShapeTail.axial_select hs hf hi' hI
  let G : AxialBlock v P := ⟨hv,hf,I,hI,hi',S,hs,θ,α,h₀⟩
  have hk' : K ⊆ interior G.K := hk
  obtain ⟨W,hW⟩ := common_gain hf hp hi.1 (ShapeExpansion.interval_compact hi) j
  letI := W
  filter_upwards [ShapeExpansion.axial_separated hi hk',
    PoleCount.axial_interactions hi hk' (PoleTest.axial_excluded G K)] with ρ hd hh hr
  have hm := G.torus (interior_subset (hk' hr))
  have hw := ShapeExpansion.axial_waves (hk' hr)
  exact ⟨hi.1 hr,G,rfl,hk' hr,hd hr,W,hW ρ hr,
    SpinZero.axial_enough hv hm.1 hm.2.1 hw (hd hr) (ShapeExpansion.axial_one (hk' hr))
      (ShapeExpansion.axial_low (hk' hr)) (SpinSource.axial_high (hk' hr) (hd hr) (hh hr (hd hr)))⟩

theorem full (hv : Calibrated v) (hf : TorusFamily P) (hp : Positive P)
    (hs : ShapeDefect.AxialProfiles v P S) (j : ℕ) : Full P.I {ρ | Good v P S j ρ} := by
  obtain ⟨K,hi,hk⟩ := Shapes.intervals hf.1 hf.2.1.nonempty
  have he : ∀ᵐ x ∂volume, ∀ i, x ∈ K i → Good v P S j x :=
    ae_all_iff.mpr (fun i => patch hv hf hp hs (hi i) j)
  refine ⟨fun _ hx => hx.1,?_⟩
  apply measure_mono_null _ (ae_iff.mp he)
  rintro x ⟨hx,hd⟩ he'
  rw [← hk] at hx
  obtain ⟨i,hm⟩ := mem_iUnion.mp hx
  exact hd (he' i (interior_subset hm))

end Corner.FibreShape
