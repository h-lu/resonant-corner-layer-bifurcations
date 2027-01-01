module
public import Resonant.Cluster.Conclusion
public import Resonant.Cluster.Moving
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {S : ι → Set ℝ} {mode : Bool}
    {K : ℕ} {dim : ι → Fin (K+1)} {d : Fin (K+1)} {H : ℕ → ℝ} {L L₀ P : ℝ}

def fiber (R : Regime ι) (dim : ι → Fin (K+1)) (d : Fin (K+1)) : Regime ι :=
  ⟨R.l ⊓ 𝓟 {i | dim i = d},R.h,R.down.mono_left inf_le_left⟩

lemma restrict_fiber {F : ι → ℕ → Prop} (hh : ∀ᶠ i in R.l, F i (dim i)) (d : Fin (K+1)) :
    ∀ᶠ i in (fiber R dim d).l, F i d := by
  apply eventually_inf_principal.mpr
  exact hh.mono fun i hi (hd : dim i = d) => hd ▸ hi

lemma combine_fibers {F : Fin (K+1) → ι → Prop}
    (hh : ∀ d, ∀ᶠ i in (fiber R dim d).l, F d i) :
    ∀ᶠ i in R.l, F (dim i) i := by
  have he := eventually_all.mpr fun d => eventually_inf_principal.mp (hh d)
  exact he.mono fun i hi => hi (dim i) rfl

def VaryingGraphs (β : Weight B) (U : Family N) (c : Line) (R : Regime ι)
    (S : ι → Set ℝ) (mode : Bool) (dim : ι → Fin (K+1)) (L L₀ P : ℝ) :=
  ∃ A : ∀ i, ChartData B (dim i),
    (∀ᶠ i in R.l, SliceOK B U β.field c (R.h i) (S i) mode L L₀ P (A i)) ∧
    (∀ n, ∀ᶠ a : ℝ in atTop, ∀ᶠ i in R.l, BoundOK B (R.h i) L P (A i) n a) ∧
    ∀ n M, ∀ᶠ i in R.l, FlatOK B (R.h i) P (A i) n M

lemma vary (h : ∀ d, UniformGraphs β U c (fiber R dim d) S mode d L L₀ P) :
    VaryingGraphs β U c R S mode dim L L₀ P := by
  unfold UniformGraphs at h
  choose A ha using h
  refine ⟨fun i => A (dim i) i,?_,?_,?_⟩
  · exact combine_fibers (dim := dim)
      (F := fun d i => SliceOK B U β.field c (R.h i) (S i) mode L L₀ P (A d i)) fun d => (ha d).1
  · intro n
    filter_upwards [eventually_all.mpr fun d => (ha d).2.1 n] with a hh
    exact combine_fibers (dim := dim)
      (F := fun d i => BoundOK B (R.h i) L P (A d i) n a) hh
  · exact fun n M => combine_fibers (dim := dim)
      (F := fun d i => FlatOK B (R.h i) P (A d i) n M) fun d => (ha d).2.2 n M

lemma choose_exponents (E : Setting β U c)
    (h : ∀ d, Windows β U (fiber R dim d) S mode d) :
    ∃ L > (0:ℝ), ∃ L₀ > (0:ℝ), ∃ P > (0:ℝ), VaryingGraphs β U c R S mode dim L L₀ P := by
  obtain ⟨L,hL,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_all.mpr fun d => (h d).uniform E)).exists
  obtain ⟨L₀,hL₀,h₀⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr hh)).exists
  obtain ⟨P,hP,hp⟩ := ((eventually_gt_atTop (0:ℝ)).and (eventually_all.mpr h₀)).exists
  exact ⟨L,hL,L₀,hL₀,P,hP,vary hp⟩


end Corner.Cluster
