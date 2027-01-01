module
public import Resonant.RankOne.Differential
public import Resonant.LogBounds.Reference

@[expose] public noncomputable section
namespace Corner.LogBounds
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff RealInnerProductSpace
open RefBuild NormalODE Outside Physical
variable {N : ℕ} {d : Data N} {x y z n : E N} {K O D : Set (E N)}
    {v : Normal} {U : Family N} {Y : E N → Line}
    {χ : Line} {h r s b : ℝ}

open Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {B : Base N} {F : Family N} {u : ℝ → X B} {a t ε : ℝ}
    {ι : Type} {R : Regime ι} {τ : ι → ℝ} {j k : ℕ}

lemma rebase (f : Line) (h t : ℝ) (j : ℕ) :
    iteratedDeriv j (fun u => f (timeH h u)) t = logD j f (timeH h t) := by
  have ht := congrFun (iteratedDeriv_comp_const_add j (fun u => f (timeH h u)) t) 0
  simpa only [timeH,Real.exp_add,← mul_assoc,add_zero,logD] using ht.symm

lemma post_linear {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : ℝ → Y}
    (T : Y →L[ℝ] Z) (hf : ContDiffAt ℝ ∞ f t) (j : ℕ) :
    iteratedDeriv j (fun s => T (f s)) t = T (iteratedDeriv j f t) := by
  change iteratedDeriv j (T ∘ f) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    T.iteratedFDeriv_comp_left hf (by simp)]
  rfl

def logField (j : ℕ) (F : Family N) : Family N :=
  fun h x => logD j (fun a => F a x) h

lemma log_real (hs : RepresentsFamily B (timeH h t) F u) (j : ℕ) :
    Realizes B (logField j F (timeH h t)) (iteratedDeriv j (fun s => u (timeH h s)) t) := by
  intro x
  have he : (fun s => F (timeH h s) x) =ᶠ[𝓝 t] fun s => u (timeH h s) x :=
    ((time_smooth h).continuous.continuousAt.eventually hs).mono fun _ hw => (hw x).2
  exact ((rebase (fun a => F a x) h t j).symm.trans (he.iteratedDeriv_eq j)).trans
    (post_linear (ContinuousMap.evalCLM ℝ x)
      (hs.smooth.comp (f := timeH h) t (time_smooth h).contDiffAt) j)

def ref (B : Base N) (U : Family N) (h : ℝ) := Away.trace B (U h)

lemma ref_real (ht : At B U h) : Realizes B (U h) (ref B U h) :=
  Away.trace_eq _ (fun _ hy => joint_slice (ht.smooth _ hy))

lemma ref_repr (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε) :
    RepresentsFamily B h U (ref B U) :=
  (isOpen_Ioo.eventually_mem ht).mono
    fun _ hh x => ⟨(hs _ hh).smooth _ x.2,ref_real (hs _ hh) x⟩

lemma err_repr (hs : Interval B U ε) (ht : h ∈ Ioo 0 ε) :
    RepresentsFamily B h (residual B.d U) (err B U) :=
  (isOpen_Ioo.eventually_mem ht).mono
    fun _ hh x => ⟨residual_joint (hs _ hh) x.2,res_real (hs _ hh) x⟩
end Corner.LogBounds
