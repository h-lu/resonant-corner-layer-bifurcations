module
public import Resonant.Carrier.Radial
public import Resonant.Curve.Smooth

@[expose] public noncomputable section
namespace Corner.Envelope
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}


def Pulse (F : ℝ → Line) := NormalODE.Schwartz univ F ∧ Function.Periodic F period

def Symbolic (l : ℤ) (F : ℝ → Line) := Both univ l F ∧ Function.Periodic F period

def Smooth (f : Line) := ContDiff ℝ ∞ f ∧ Function.Periodic f period

def row (f : Line) : ℝ → Line := fun _ => f

def toWave (F : ℝ → Line) : Wave := fun z x => (F x z : ℂ)

def normal (F : ℝ → Line) := fun x => deriv (F x)

def circle (F : ℝ → Line) := fun x z => deriv (fun t => F t z) x

lemma base (hv : Calibrated v) : Pulse (row v.φ) :=
  ⟨fun m _ hσ => tail_symbol _ hv.smooth hσ hv.tail (Eventually.of_forall fun _ => rfl) m,
    fun _ => rfl⟩

lemma smooth (hf : Symbolic l F) : ContDiff ℝ ∞ (Function.uncurry F) :=
  contDiff_iff_contDiffAt.mpr fun p => hf.1.reg p.1 trivial p.2

lemma Symbolic.scale (hf : Symbolic l F) (ha : Smooth a) :
    Symbolic l (fun x z => a x * F x z) :=
  ⟨hf.1.by_coeff (p := a) (fun _ _ => ha.1.contDiffAt) isOpen_univ,
    fun x => by simp only [ha.2 x,hf.2 x]⟩

lemma Symbolic.deriv (hf : Symbolic l F) : Symbolic (l-1) (normal F) := by
  have he : normal F = rd F 1 := by ext; simp [normal,rd]
  rw [he]
  exact ⟨by simpa using hf.1.line 1,fun x => congrArg (iteratedDeriv 1) (hf.2 x)⟩

lemma Symbolic.angle (hf : Symbolic l F) : Symbolic l (circle F) := by
  have he : circle F = pd F 1 := by ext; simp [pd,circle]
  refine ⟨he.symm ▸ hf.1.dir isOpen_univ 1,fun x => ?_⟩
  ext z
  have hp : Function.Periodic (fun t => F t z) period := fun t => congrFun (hf.2 t) z
  exact Strip.deriv_periodic hp x

lemma Pulse.sym (hf : Pulse F) (l : ℤ) : Symbolic l F := ⟨hf.1 l,hf.2⟩

lemma Pulse.deriv (hf : Pulse F) : Pulse (normal F) :=
  ⟨fun l => by simpa using ((hf.sym (l+1)).deriv.1),(hf.sym 0).deriv.2⟩

lemma Pulse.angle (hf : Pulse F) : Pulse (circle F) :=
  ⟨fun l => (hf.sym l).angle.1,(hf.sym 0).angle.2⟩

lemma Pulse.scale (hf : Pulse F) (ha : Smooth a) : Pulse (fun x z => a x * F x z) :=
  ⟨fun l => ((hf.sym l).scale ha).1,((hf.sym 0).scale ha).2⟩

lemma Pulse.mul (hf : Pulse F) (hg : Symbolic l G) : Pulse (F*G) :=
  ⟨fun m => by simpa only [sub_add_cancel] using (hf.1 (m-l)).mul hg.1 isOpen_univ,
    fun x => by simp only [Pi.mul_apply,hf.2 x,hg.2 x]⟩

lemma Pulse.sub (hf : Pulse F) (hg : Pulse G) : Pulse (F-G) :=
  ⟨fun m => (hf.1 m).minus (hg.1 m) isOpen_univ,
    fun x => by simp only [Pi.sub_apply,hf.2 x,hg.2 x]⟩


end Corner.Envelope
