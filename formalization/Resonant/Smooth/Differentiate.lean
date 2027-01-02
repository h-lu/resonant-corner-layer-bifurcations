module
public import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
public import Resonant.Smooth.Jet
public import Resonant.Smooth.Glue
public import TauCeti.Analysis.PDE.WeakLaplacian
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


open scoped Laplacian
open TauCeti.MeasureTheory

lemma Bar.lp (h : Bar d n f) (hd : Geometry d) : MemLp f 2 (volume.restrict d.Ω) := by
  obtain ⟨g,hg,he⟩ := h.extension hd
  exact (mem_of_continuous hd (f := g)
    (fun x _ => (hg x).continuous.continuousWithinAt)).ae_eq
      ((ae_restrict_mem hd.isOpen.measurableSet).mono fun _ hx => he hx)

lemma Bar.weak (h : Bar d (n+1) f) (hd : Geometry d) (v : E N) :
    HasWeakLineDerivOn volume hd.openSet f (D f v) v :=
  hasWeakLineDerivOn_of_hasLineDerivAt
    ((h.cont hd).locallyIntegrableOn hd.isOpen.measurableSet)
    (((h.dir hd v).cont hd).locallyIntegrableOn hd.isOpen.measurableSet)
    fun _ hx => (h.diff hx).hasFDerivAt.hasLineDerivAt v

lemma lap_deriv_test (hd : Geometry d) (hg : ClassicalField d g) (hL : Bar d 1 (Lap g))
    (v : E N) (φ : 𝓓(hd.openSet,ℝ)) :
    (∫ x, Δ (φ : Field N) x • D g v x) = ∫ x, φ x • D (Lap g) v x := by
  have h₂ : ContDiffOn ℝ 2 g (hd.openSet : Set (E N)) :=
    fun _ hx => (hg.1 _ (subset_closure hx)).contDiffWithinAt
  have hw : HasWeakLineDerivOn volume hd.openSet g (D g v) v :=
    hasWeakLineDerivOn_of_hasLineDerivAt
      (h₂.continuousOn.locallyIntegrableOn hd.isOpen.measurableSet)
      ((show ContinuousOn (D g v) d.Ω from fun _ hx => (D_smooth
        (hg.1 _ (subset_closure hx)) v).continuousAt.continuousWithinAt).locallyIntegrableOn
          hd.isOpen.measurableSet) fun _ hx =>
      ((hg.1 _ (subset_closure hx)).differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt v
  have h₁ := hw.integral_lineDeriv_smul_eq_neg_integral_smul
    (LineDeriv.laplacianCLM ℝ (E N) 𝓓(hd.openSet,ℝ) φ)
  have h₃ := (hL.weak hd v).integral_lineDeriv_smul_eq_neg_integral_smul φ
  simp only [TestFunction.laplacianCLM_apply] at h₁
  rw [← neg_inj,← h₁,← h₃]
  simp_rw [← TestFunction.lineDerivOp_apply, TestFunction.lineDerivOp_laplacianCLM,
    TestFunction.laplacianCLM_apply]
  exact h₂.integral_laplacian_smul_eq_integral_smul_laplacian _

lemma poisson (hd : Geometry d) (hf : ∀ y ∈ d.closed, ContDiffAt ℝ 1 f y) (hg : Bar d 0 g)
    (he : ∀ φ : 𝓓(hd.openSet,ℝ), (∫ x, Δ (φ : Field N) x • f x) = ∫ x, φ x • g x)
    (hx : x ∈ d.Ω) : ContDiffAt ℝ 2 f x ∧ Lap f x = g x := by
  obtain ⟨w,hw⟩ := classical hd hf
  have h₀ : LocHalf hd.openSet (-g) := fun _ hy => (hg.half hd hy).neg
  have h₁ : MemLp (-g) 2 (volume.restrict d.Ω) := (hg.lp hd).neg
  have h₂ := energyFormH1_one_zero_zero_eq_setIntegral_of_forall_integral_laplacian_smul_eq
    (u := w) (w := f) hw.1 h₁ (by intro φ; simp only [Pi.neg_apply,smul_neg,integral_neg,neg_neg]; exact he φ)
  have h₃ : ContDiffOn ℝ 2 (precise w) d.Ω ∧ ∀ y ∈ d.Ω, -Lap (precise w) y = (-g) y := by
    cases N with
    | zero => exact (Nat.lt_irrefl 0 hd.nontrivialDim).elim
    | succ n =>
      exact contDiffOn_preciseRepresentative_and_neg_laplacian_eq
        half_pos' half_lt_one h₁ h₂ le_rfl h₀
  have h₄ : EqOn (precise w) f d.Ω := eqOn_preciseRepresentative_of_continuousOn hd.isOpen
    (W1p.hasWeakFDerivOn w).locallyIntegrableOn hw.1
    (fun y hy => (hf y (subset_closure hy)).continuousAt.continuousWithinAt)
  have hh := h₄.eventuallyEq_of_mem (hd.isOpen.mem_nhds hx)
  refine ⟨(h₃.1.contDiffAt (hd.isOpen.mem_nhds hx)).congr_of_eventuallyEq hh.symm,?_⟩
  rw [Lap,← (InnerProductSpace.laplacian_congr_nhds hh).eq_of_nhds]
  exact neg_injective (h₃.2 x hx)

lemma differentiated (hd : Geometry d) (hg : ClassicalField d g) (hL : Bar d 1 (Lap g))
    (v : E N) (hx : x ∈ d.Ω) : ContDiffAt ℝ 2 (D g v) x ∧ Lap (D g v) x = D (Lap g) v x :=
  poisson hd (fun _ hy => D_smooth (hg.1 _ hy) v) (hL.dir hd v) (lap_deriv_test hd hg hL v) hx

end Corner.Up

