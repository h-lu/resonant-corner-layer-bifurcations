module
public import Resonant.Directional.Aligned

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


open RealBounds

lemma anchor (s : Joint B U H J L A₀ c K T q β p Φ Ψ)
    (hp : 0 < p) (hb : A₀ + 5*K < β)
    (hr : RealPaths B.d.Ω H L A₀ T p f)
    (he : ∀ i j, (f i j).data 0 = B.d ∧ (f i j).ref 0 = U ∧
      (f i j).graph 0 = (charts B U H J K Φ Ψ i).toRealChart) :
    Anchor B (indexed s.prepared.down ι) L A₀ K T p β (Function.uncurry f)
      (fun i => charts B U H J K Φ Ψ i.1) (fun i => Spectra B U H J K i.1) := by
  let R := indexed s.prepared.down ι
  have hc : ∀ᶠ i in R.l, ∀ t ∈ times R p i,
      pars B R (Function.uncurry f) K i 0 t = params B U (J i.1) (H i.1) (H i.1^K) t ∧
      spans B R (Function.uncurry f) K i 0 t = spanY B U (J i.1) (H i.1) (H i.1^K) t := by
    apply indexed_iff.mpr
    filter_upwards [s.strips] with i hi j t ht
    obtain ⟨ha,hu,hg⟩ := he i j
    unfold pars spans
    simp only [Function.uncurry_def,ha,hu,hg]
    exact (Fixed.alignment hi ((abs_le.mpr ht).trans hi.room.le)).core _
  have ht := (project_window s.prepared.down ι p)
  have hs : ∀ᶠ i in R.l, Local B U (J i.1) (H i.1) L A₀ c K T q β p (Φ i.1) (Ψ i.1) :=
    indexed_iff.mpr (s.strips.mono fun _ hi _ => hi)
  refine ⟨⟨indexed_paths s.prepared.down hp hr,
    s.power,hb,(s.small.comp ht).congr' (over_iff.mpr ?_),?_,?_,?_⟩,
    fun i => (he i.1 i.2).2.2.symm,?_,?_⟩
  · exact hc.mono fun _ hi t ht => (hi t ht).1.symm
  · filter_upwards [hc,hs] with i hi h t ht
    rw [(hi t ht).1,(hi t ht).2]
    exact h.data.interior _ ((abs_le.mpr ht).trans h.room.le)
  · filter_upwards [hc,hs] with i hi h t ht
    rw [(hi t ht).1]
    exact Corner.Germ.Morse.Strip.interior (h.data.tests _ ((abs_le.mpr ht).trans h.room.le))
  · apply indexed_iff.mpr
    filter_upwards [s.strips] with i hi j z hz
    obtain ⟨ha,hu,hg⟩ := he i j
    simp only [waves,Function.uncurry_def,ha,hu,hg]
    exact Fixed.match_base hi ((abs_le.mpr hz.1).trans hi.room.le) (abs_le.mpr hz.2)
  · apply indexed_iff.mpr
    filter_upwards [s.spectrum] with i hi j
    simp only [Function.uncurry_def,(he i j).1,(he i j).2.1]
    exact hi
  · apply indexed_iff.mpr
    filter_upwards [s.strips] with i hi j t ht
    obtain ⟨ha,hu,hg⟩ := he i j
    simp only [chart,level,Function.uncurry_def,ha,hu,hg]
    exact Fixed.germ hi ht

lemma extend (s : Joint B U H J L A₀ c K T q β p Φ Ψ)
    (hp : 0 < p) (hb : A₀ + 5*K < β) :
    Extends B.d U H L A₀ T p β (charts B U H J K Φ Ψ) (Spectra B U H J K) :=
  fun _ _ hr he => (anchor s hp hb hr he).finish

lemma through (s : Joint B U H J L A₀ c K T q β p Φ Ψ)
    (hp : 0 < p) (hb : A₀ + 5*K < β) :
    ThroughChart B.d U H L A₀ T p (charts B U H J K Φ Ψ) :=
  s.through (extend s hp hb)
end Corner.Directional
