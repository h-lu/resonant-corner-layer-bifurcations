module
public import Resonant.Smooth.Trace

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}
variable {z w : X P} {p q : Fin N → X P}


/-- The derivatives are classical on Ω with **continuous** traces
on the fixed closure. -/
def Grad (z : X P) (p : Fin N → X P) :=
  ∀ x ∈ P.d.Ω, DifferentiableAt ℝ (extn z) x ∧
    ∀ i, D (extn z) (standard i) x = extn (p i) x

def forms (p : Fin N → X P) : C(↥P.d.closed,E N →L[ℝ] ℝ) :=
  ⟨fun y => ∑ i, p i y • (EuclideanSpace.proj i : E N →L[ℝ] ℝ),by fun_prop⟩

def atForm (p : Fin N → X P) (x : E N) :=
  ∑ i, extn (p i) x • (EuclideanSpace.proj i : E N →L[ℝ] ℝ)

lemma atForm_eq (p : Fin N → X P) (hx : x ∈ P.d.closed) :
    atForm p x = forms p ⟨x,hx⟩ := by simp only [atForm,forms,extn_eq _ hx,ContinuousMap.coe_mk]

lemma forms_cont (P : Base N) : Continuous (forms (P := P)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [forms,ContinuousMap.coe_mk]
  fun_prop

lemma atForm_standard (p : Fin N → X P) (x : E N) (i : Fin N) :
    atForm p x (standard i) = extn (p i) x := by
  classical
  simp [atForm,standard]

lemma Grad.has (h : Grad z p) (hx : x ∈ P.d.Ω) :
    HasFDerivAt (extn z) (atForm p x) x := by
  have hh : fderiv ℝ (extn z) x = atForm p x := by
    apply ContinuousLinearMap.ext
    intro v
    have hc := congrArg (fderiv ℝ (extn z) x) (vector_sum v)
    have ht := congrArg (atForm p x) (vector_sum v)
    simp only [map_sum,map_smul,smul_eq_mul,atForm_standard] at hc ht
    rw [← hc,← ht]
    exact Finset.sum_congr rfl fun i _ => congrArg (v i * ·) ((h _ hx).2 i)
  rw [← hh]
  exact (h _ hx).1.hasFDerivAt

lemma Grad.unique (hp : Grad z p) (hq : Grad z q) : p = q := by
  funext i
  have he : EqOn (extn (p i)) (extn (q i)) P.d.Ω :=
    fun x hx => ((hp x hx).2 i).symm.trans ((hq x hx).2 i)
  have h := eq_closed P.ok (extn_cont _) (extn_cont _)
    ((ae_restrict_mem P.ok.isOpen.measurableSet).mono fun _ hx => he hx)
  exact ContinuousMap.ext fun y => by simpa using h y.2

lemma Grad.limit {Z : ℕ → X P} {A : ℕ → Fin N → X P}
    (h : ∀ j, Grad (Z j) (A j)) (hz : Tendsto Z atTop (𝓝 z)) (hp : Tendsto A atTop (𝓝 p)) :
    Grad z p := by
  have ht := ContinuousMap.tendsto_iff_tendstoUniformly.mp
    (((forms_cont P).tendsto p).comp hp)
  have ht' : TendstoUniformlyOn (fun j => atForm (A j)) (atForm p) atTop P.d.Ω := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp ht ε hε] with j hj y hy
    rw [atForm_eq _ (subset_closure hy),atForm_eq _ (subset_closure hy)]
    exact hj _
  have ha (x) (hx : x ∈ P.d.Ω) : Tendsto (fun j => extn (Z j) x) atTop (𝓝 (extn z x)) := by
    simp only [extn_eq _ (subset_closure hx)]
    exact (((ContinuousMap.evalCLM (M := ℝ) ℝ (⟨x,subset_closure hx⟩ : P.d.closed)).continuous).tendsto _).comp hz
  intro x hx
  have hh := hasFDerivAt_of_tendstoUniformlyOn P.ok.isOpen ht'
    (fun j _ hy => (h j).has hy) ha hx
  exact ⟨hh.differentiableAt,fun i => by rw [D,hh.fderiv,atForm_standard]⟩

lemma Grad.bound (h : Grad z p) (hx : x ∈ P.d.Ω) :
    ‖fderiv ℝ (extn z) x‖ ≤ ‖forms p‖ := by
  rw [(h.has hx).fderiv,atForm_eq _ (subset_closure hx)]
  exact (forms p).norm_coe_le_norm _

end Corner.Up

