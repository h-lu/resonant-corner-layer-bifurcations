module
public import Resonant.Azimuthal.Directions

@[expose] public noncomputable section
namespace Corner.Azimuthal
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Meridian.Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}

def current (S : Meridian.Scale) (M : Cylinder) (h : ℝ) (I : Strip.Axis)
    (F : CylinderOp.Space) : CylinderOp.Space :=
  fun p => flux S M h I (slice F p.2.2) p.1 p.2.1

lemma current_eq (S : Meridian.Scale) (M : Cylinder) (h : ℝ) (I : Strip.Axis)
    (F : CylinderOp.Space) (p : Slot) :
    current S M h I F p = ∑ J, (matrix S M h (pairOf p) I J:ℂ) * jet J F p := by
  simp only [current,flux,Finset.sum_apply,Pi.mul_apply,Strip.asWave,pairOf,jet]

lemma current_smooth (hd : Strip.Valid M h) (hf : ContDiff ℝ ∞ F)
    (S : Meridian.Scale) (I : Strip.Axis) : ContDiff ℝ ∞ (current S M h I F) := by
  rw [funext (current_eq S M h I F)]
  exact ContDiff.sum fun J _ => (Complex.ofRealCLM.contDiff.comp
    ((mult hd S I J).1.comp (f := pairOf) (contDiff_fst.prodMk contDiff_snd.fst))).mul
    (jet_smooth hf J)

lemma sum (g : Strip.Axis → ℝ → ℂ) (hg : ∀ j, Continuous (g j)) (m : ℤ) :
    coeff m (fun t => ∑ j, g j t) = ∑ j, coeff m (g j) := by
  simp only [coeff,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => int (hg j) m),Finset.mul_sum]

lemma current_read (hf : ContDiff ℝ ∞ F) (S : Meridian.Scale) (M : Cylinder)
    (h : ℝ) (I : Strip.Axis) (m : ℤ) :
    read (current S M h I F) m = flux S M h I (read F m) := by
  funext z x
  let g (J : Strip.Axis) (t) := (matrix S M h (z,x) I J:ℂ) * jet J F (z,x,t)
  have hg (J) : Continuous (g J) := continuous_const.mul (line (jet_smooth hf J) z x).continuous
  simp only [read,current_eq,flux,Finset.sum_apply,Pi.mul_apply,Strip.asWave,pairOf]
  rw [sum g hg]
  apply Finset.sum_congr rfl
  intro J _
  unfold g
  rw [mul]
  exact congrArg (_ * ·) (congrFun (congrFun (jet_read hf J m) z) x)

lemma sub_read (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G) (m : ℤ) :
    read (F - G) m = read F m - read G m :=
  funext fun z => funext fun x => sub (line hf z x).continuous (line hg z x).continuous m

lemma smul_read (a : ℂ) (F : CylinderOp.Space) (m : ℤ) :
    read (a • F) m = a • read F m :=
  funext fun z => funext fun x => mul m a (fun t => F (z,x,t))

end Corner.Azimuthal
