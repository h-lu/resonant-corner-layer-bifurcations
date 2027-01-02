module
public import Resonant.TorusJet.Metric

@[expose] public noncomputable section
namespace Corner.TorusJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open NormalODE
variable {K : Set ℝ} {W : ShapeJets} {P : Revolution} {Y : ℝ → Cylinder} {w : Line}
  {z : ℝ} {p : ℝ × ℝ}


def approx (W : ShapeJets) (ρ s h x : ℝ) := W 0 ρ s x + h * W 1 ρ s x

def slice (W : ShapeJets) (ρ x : ℝ) (j : ℕ) : Line := fun s => W j ρ s x

def ShapeReg (W : ShapeJets) (ρ : ℝ) := ∀ j s x, ContDiffAt ℝ ∞
  (fun p : ℝ × ℝ × ℝ => W j p.1 p.2.1 p.2.2) (ρ,s,x)

lemma ShapeReg.slice (hw : ShapeReg W ρ) (x : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (slice W ρ x j) := by
  rw [contDiff_iff_contDiffAt]
  exact fun s => (hw j s x).comp (f := fun t => (ρ,t,x)) s
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma ShapeReg.approx (hw : ShapeReg W ρ) (s x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (approx W ρ s)) (0,x) := by
  have hh (j) := (hw j s x).comp (f := fun p : ℝ × ℝ => (ρ,s,p.2)) (0,x)
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  exact (hh 0).add (contDiffAt_fst.mul (hh 1))

lemma sum_deriv (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s h : ℝ) :
    deriv (fun t => f t + h*g t) s = deriv f s + h * deriv g s := by
  exact ((hf.differentiable (by simp) s).hasDerivAt.add
    ((hg.differentiable (by simp) s).hasDerivAt.const_mul h)).deriv

lemma sum_second (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s h : ℝ) :
    iteratedDeriv 2 (fun t => f t + h*g t) s = iteratedDeriv 2 f s + h * iteratedDeriv 2 g s := by
  have hh : deriv (fun t => f t + h*g t) = fun t => deriv f t + h * deriv g t :=
    funext fun t => sum_deriv hf hg t h
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,hh]
  exact sum_deriv (contDiff_infty_iff_deriv.mp hf).2 (contDiff_infty_iff_deriv.mp hg).2 s h


end Corner.TorusJet
