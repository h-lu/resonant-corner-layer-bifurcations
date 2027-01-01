module
public import Resonant.Reference.Pull
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace NormalODE
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {O K : Set X} {P : Set Y}
    {x e : X} {F G : X → Line} {σ t s : ℝ} {m n : ℤ} {i j k : ℕ}

abbrev unitI := Icc (0:ℝ) 1

lemma unit_integrable : Integrable (fun _ : unitI => (1:ℝ)) volume :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
    (show IntegrableOn (fun _ : ℝ => (1:ℝ)) unitI volume from continuous_const.integrableOn_Icc)

variable {B : Set (X × ℝ)} {u : X × ℝ → Line}

def avg (u : X × ℝ → Line) (x : X) (s : ℝ) :=
  ∫ a : unitI, (1:ℝ) • u (x,a) s

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma avg_val (u : X × ℝ → Line) (x : X) (s : ℝ) :
    avg u x s = ∫ a in (0:ℝ)..1, u (x,a) s := by
  simp only [avg,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc,one_smul]

def swapD (B : Set (X × ℝ)) := {z : (X × ℝ) × ℝ | (z.1.1,z.2) ∈ B}
def swapF (u : X × ℝ → Line) := fun z : (X × ℝ) × ℝ => u (z.1.1,z.2) z.1.2

omit [NormedSpace ℝ X] in
lemma swap_open (hb : IsOpen B) : IsOpen (swapD B) :=
  hb.preimage (show Continuous (fun z : (X × ℝ) × ℝ => (z.1.1,z.2)) by fun_prop)

lemma swap_reg (hu : Reg B u) : ContDiffOn ℝ ∞ (swapF u) (swapD B) :=
  fun z hz => ((hu _ hz z.1.2).comp (f := fun w : (X × ℝ) × ℝ => ((w.1.1,w.2),w.1.2)) z
    ((contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd)).contDiffWithinAt

lemma avg_reg (hu : Reg B u) (hb : IsOpen B) (ho : IsOpen O) (hm : O ×ˢ unitI ⊆ B) :
    Reg O (avg u) := by
  have hs := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := ⊤) (U := O ×ˢ univ)
    unit_integrable continuous_subtype_val (swap_open hb) (swap_reg hu)
    (fun _ hz w => hm ⟨hz.1,w.2⟩)
  exact fun _ hx _ => hs.contDiffAt ((ho.prod isOpen_univ).mem_nhds ⟨hx,mem_univ _⟩)

lemma avg_fderiv (hu : Reg B u) (hb : IsOpen B) (hx : ∀ t ∈ unitI, (x,t) ∈ B)
    (s : ℝ) (w : X × ℝ) :
    fderiv ℝ (Function.uncurry (avg u)) (x,s) w =
      ∫ t : unitI, (1:ℝ) • fderiv ℝ (Function.uncurry u) ((x,t),s) ((w.1,0),w.2) := by
  have hv : ContDiffOn ℝ 1 (swapF u) (swapD B) := (swap_reg hu).of_le (by simp)
  have hk : ∀ a : unitI, ((x,s),a.val) ∈ swapD B := fun a => hx _ a.2
  have hf := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn unit_integrable
    continuous_subtype_val (swap_open hb) hv hk
  have hi := TauCeti.integrable_smul_of_continuousOn unit_integrable continuous_subtype_val
    ((ContDiffOn.fderiv_partial_of_isOpen (m := 0) (F := swapF u) (by simpa only [zero_add] using hv) (swap_open hb)).continuousOn) hk
  refine (DFunLike.congr_fun hf.fderiv w).trans ?_
  rw [ContinuousLinearMap.integral_apply hi]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  have hd := ((hu _ (hx _ a.2) s).differentiableAt (by simp)).hasFDerivAt
  have ht : HasFDerivAt (fun z : X × ℝ => ((z.1,a.val),z.2))
      (((ContinuousLinearMap.fst ℝ X ℝ).prod 0).prod (ContinuousLinearMap.snd ℝ X ℝ)) (x,s) :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)).prodMk hasFDerivAt_snd
  simp only [one_smul]
  exact DFunLike.congr_fun (hd.comp (x,s) ht).fderiv w

end Corner.RefBuild
