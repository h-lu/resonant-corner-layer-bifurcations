module
public import Resonant.Scalar.Tangent

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


def dispersion (w : Spec A) := w.2 - rhs w

lemma invert_dispersion : ∃ g, Inverse (dispersion (A := A)) g := by
  have hr : ContDiffAt ℝ ω (dispersion (A := A)) 0 := contDiffAt_snd.sub rhs_reg
  exact inverse hr (Eventually.of_forall fun _ => by simp [dispersion,rhs,test])

def invDisp (w : Spec A) := (invert_dispersion (A := A)).choose w

lemma invDisp_spec : Inverse (dispersion (A := A)) invDisp :=
  (invert_dispersion (A := A)).choose_spec

def branch (z : Arg A) := invDisp (z,0)

lemma branch_zero : branch (0:Arg A) = 0 := invDisp_spec.zero

lemma branch_reg : ContDiffAt ℝ ω (branch (A := A)) 0 :=
  invDisp_spec.analytic.comp (f := fun z => (z,0)) 0 (contDiffAt_id.prodMk contDiffAt_const)

lemma branch_eq : ∀ᶠ z in 𝓝 (0:Arg A), branch z = rhs (z,branch z) := by
  have ht : Tendsto (fun z : Arg A => (z,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (ht.eventually invDisp_spec.right).mono fun _ h => sub_eq_zero.mp h

lemma branch_critical : ∀ᶠ z in 𝓝 (0:Arg A), dx f z = 0 → branch z = 0 := by
  have ht : Tendsto (fun z : Arg A => (z,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually invDisp_spec.left,rhs_zero] with z hi hr hd
  rw [dispersion,hr,hd,sub_zero] at hi
  exact hi

lemma branch_axis : ∀ᶠ q in 𝓝 (0:ℝ), branch (A := A) (0,q) = 2*q := by
  have ht : Tendsto (fun t => ((0:Param A),t)) (𝓝 (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually branch_eq] with t h
  simpa only [rhs,test,Prod.fst_zero,Prod.snd_zero,zero_apply,zero_add,mul_zero,
    add_zero] using h

def translate (z : Arg A) : Arg A := (z.1,(form A).X z)
def level (z : Arg A) := branch (translate z)

lemma translate_reg : ContDiffAt ℝ ω (translate (A := A)) 0 :=
  contDiffAt_fst.prodMk (form A).inv.analytic

lemma translate_zero : translate (0:Arg A) = 0 := by
  rw [translate,(form A).inv.zero]
  rfl

lemma level_reg : ContDiffAt ℝ ω (level (A := A)) 0 :=
  ContDiffAt.comp (g := branch) 0 (by rw [translate_zero]; exact branch_reg) translate_reg

lemma level_axis : ∀ᶠ t in 𝓝 (0:ℝ), level (A := A) (0,t) = 2*t := by
  filter_upwards [(form A).X_axis,branch_axis (A := A)] with t ht hb
  rwa [level,translate,ht]

lemma level_zero : ∀ᶠ p in 𝓝 (0:Param A), level (p,0) = 0 := by
  have ht : Tendsto (fun p => (p,(form A).c p)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds ((form A).crit.zero ▸ (form A).crit.reg.continuousAt.tendsto)
  filter_upwards [(form A).X_center,(form A).crit.critical,
    ht.eventually branch_critical] with p h₁ h₂ h₃
  rw [level,translate,h₁]
  exact h₃ h₂

end Corner.ScalarModel
