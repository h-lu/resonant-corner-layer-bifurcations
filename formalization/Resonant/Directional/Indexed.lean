module
public import Resonant.Directional.Anchor
public import Resonant.RealBounds.Fixed

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Turning
variable {ι : Type} {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {f : ℕ → ι → RealPath N}
  {χ₀ : ℕ → ScalarChart N} {F₀ : ℕ → ℝ → ℂ → ℂ} {K T β p L A₀ q c : ℝ}


def indexed (hh : Down H) (ι : Type) : Regime (ℕ × ι) :=
  across (centers hh) (fun _ => univ)

lemma indexed_iff {hh : Down H} {P : ℕ × ι → Prop} :
    (∀ᶠ i in (indexed hh ι).l, P i) ↔ ∀ᶠ i in atTop, ∀ j, P (i,j) :=
  ⟨fun h => (over_iff.mp h).mono fun _ hi j => hi j trivial,
    fun h => over_iff.mpr (h.mono fun _ hi j _ => hi j)⟩

lemma project_window (hh : Down H) (ι : Type) (p : ℝ) :
    Tendsto (fun z : (ℕ × ι) × ℝ => (z.1.1,z.2))
      (during (indexed hh ι) p).l (Mixed.window hh p).l := by
  intro s hs
  apply over_iff.mpr
  have he : ∀ᶠ z in (Mixed.window hh p).l, z ∈ s := hs
  exact (boxes_iff.mp he).mono fun _ hi _ _ t ht => hi t (abs_le.mpr ht)

lemma indexed_paths (hh : Down H) (hp : 0 < p) (hr : RealPaths B.d.Ω H L A₀ T p f) :
    Paths B (indexed hh ι) L A₀ T p (Function.uncurry f) := by
  refine ⟨hp,indexed_iff.mpr hr.1,fun k => ?_⟩
  obtain ⟨C,hc,hb⟩ := hr.2.1 k
  exact ⟨C,hc,indexed_iff.mpr hb⟩

lemma Anchor.finish {hh : Down H} (s : Anchor B (indexed hh ι) L A₀ K T p β (Function.uncurry f)
    (fun i => χ₀ i.1) (fun i => F₀ i.1)) :
    ∃ X G, (∀ i j, X i j 0 = χ₀ i ∧ G i j 0 = F₀ i) ∧ SpectralPaths H L T p β f X G := by
  let R := indexed hh ι
  let X := pin (fun i : ℕ × ι => χ₀ i.1) (chart B R (Function.uncurry f) K)
  let G := pin (fun i : ℕ × ι => F₀ i.1) (level B R (Function.uncurry f) K)
  refine ⟨fun i j => X (i,j),fun i j => G (i,j),fun i j => ⟨pin_zero ..,pin_zero ..⟩,
    indexed_iff.mp s.graph,fun _ he => indexed_iff.mp (s.at_zero he),fun k => ?_,fun k l => ?_⟩
  · obtain ⟨C,hc,hb⟩ := s.scale_bound k
    exact ⟨C,hc,indexed_iff.mp hb⟩
  · obtain ⟨C,hc,hb⟩ := s.hol_bound k l
    exact ⟨C,hc,indexed_iff.mp hb⟩
end Corner.Directional
