module
public import Resonant.Surface.Green

@[expose] public noncomputable section
namespace Corner.Surface
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}

def energy (d : Data N) (D : Set (E N)) (f g : Field N) :=
  ∫ y in D, ⟪grad d f y,grad d g y⟫ ∂area N

def form (d : Data N) (D : Set (E N)) (a : ℝ) (V f g : Field N) :=
  a * energy d D f g + surfacePair D (V*f) g

def op (d : Data N) (a : ℝ) (V f : Field N) : Field N :=
  fun y => -a * surfaceLap d f y + V y * f y

lemma integral (hd : Geometry d) (hD : Label d D) (hf : ContinuousOn f D) :
    IntegrableOn f D (area N) := by
  have := Tube.finite hd hD.1
  have he := hf.integrableOn_compact (μ := (area N).restrict D) (Locality.label_compact hd hD)
  rwa [IntegrableOn,Measure.restrict_restrict_of_subset Subset.rfl] at he

lemma energy_comm (d : Data N) (D : Set (E N)) (f g : Field N) :
    energy d D f g = energy d D g f := by
  unfold energy
  congr 1
  funext y
  rw [real_inner_comm]

lemma form_comm (d : Data N) (D : Set (E N)) (a : ℝ) (V f g : Field N) :
    form d D a V f g = form d D a V g f := by
  rw [form,form,energy_comm]
  congr 1
  unfold surfacePair
  congr 1
  funext y
  simp only [Pi.mul_apply]
  ring

lemma parts (hd : Geometry d) (hD : Label d D) (hf : C2 D f) (hg : C2 D g) :
    energy d D f g = -surfacePair D (surfaceLap d f) g := by
  have he := green hd hD hf hg
  rw [integral_add (f := fun y => g y * surfaceLap d f y)
    (g := fun y => ⟪grad d g y,grad d f y⟫) (integral hd hD (hg.cont.mul (lap_cont hd hD hf)))
    (integral hd hD ((grad_cont hd hD hg).inner (grad_cont hd hD hf)))] at he
  rw [energy_comm,eq_neg_iff_add_eq_zero,add_comm]
  simpa only [surfacePair,energy,mul_comm] using he

lemma apply_op (hd : Geometry d) (hD : Label d D) (hf : C2 D f) (hg : C2 D g)
    (hv : ContinuousOn V D) (a : ℝ) :
    form d D a V f g = surfacePair D (op d a V f) g := by
  rw [form,parts hd hD hf hg]
  simp only [surfacePair,op,Pi.mul_apply,add_mul,mul_assoc]
  rw [integral_add (f := fun y => -a * (surfaceLap d f y * g y))
    (g := fun y => V y * (f y * g y)) ((integral hd hD ((lap_cont hd hD hf).mul hg.cont)).const_mul _)
    (integral hd hD (hv.mul (hf.cont.mul hg.cont))),integral_const_mul]
  ring

lemma effective_eq (v : Normal) (d : Data N) (W : Coeff N) (h : ℝ) (f : Field N) :
    effective v d W h f = op d (h^2) (fun y => h*beta v d W y-alpha v d y) f := rfl

end Corner.Surface
