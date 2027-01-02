module
public import Resonant.Slow.Convolution

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}

open Finset
lemma endpoint (x : E N) (s : ℝ) (W Y : Coeff N) (n : ℕ) :
    convolution (RefBuild.value Y x s) (RefBuild.value W x s) n =
      drag W Y n x s + Y n x s * W 0 x s := by
  rw [convolution,sum_range_succ,drag]
  simp only [Finset.sum_apply,Pi.mul_apply,RefBuild.value,Nat.sub_self]
  exact congrArg (· + Y n x s * W 0 x s)
    (sum_congr rfl (fun _ _ => mul_comm ..))

lemma Formal.algebra (hy : Formal T K W B Y) (hx : x ∈ region T) (s : ℝ) :
    let c := convolution (RefBuild.value Y x s) (RefBuild.value W x s)
    c + c - verticalSeq Y x s =
      RefBuild.value B x s + delay (middleSeq T.ρ Y x s) + delay (delay (horizontalSeq Y x s)) := by
  ext n
  have he := congrFun (hy.eqn n x hx) s
  simp only [Pi.sub_apply,Pi.add_apply,verticalSeq,endpoint]
  simp only [NormalODE.act,A,sourceAt,Pi.sub_apply,Pi.add_apply] at he
  cases n with
  | zero =>
    simp only [delay,ite_true,Nat.zero_le,Pi.zero_apply,RefBuild.value,rd] at he ⊢
    linarith only [he]
  | succ n =>
    cases n with
    | zero =>
      simp only [delay,ite_true,Nat.succ_ne_zero,ite_false,Nat.sub_self,le_refl,
        Pi.zero_apply,RefBuild.value,middleSeq,rd] at he ⊢
      linarith only [he]
    | succ n =>
      simp only [delay,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.succ_le_succ_iff,
        Nat.le_zero_eq,show n+1+1-2 = n by omega,RefBuild.value,middleSeq,horizontalSeq,rd] at he ⊢
      linarith only [he]

def remainder (T : Collar d) (W Y : Coeff N) (n : ℕ) (h : ℝ) (x : E N) :=
  let s := T.ρ x / h
  2*high n h (RefBuild.value Y x s) (RefBuild.value W x s) - middleSeq T.ρ Y x s n -
    delay (horizontalSeq Y x s) n - h*horizontalSeq Y x s n

def operate (g : Field N) (h : ℝ) (f : Field N) :=
  fun x => -(h^2)*Lap f x + g x*f x

lemma formula (hd : Geometry d) (hy : Formal T K W B Y) (hx : x ∈ region T)
    (n : ℕ) (hh : 0 < h) :
    operate ((2:ℝ) • innerSum T.ρ W n h) h (innerSum T.ρ Y n h) x - innerSum T.ρ B n h x =
      h^(n+1) * remainder T W Y n h x := by
  have hi := identity (hy.algebra hx (T.ρ x/h)) n h
  rw [operate,sum_lap (region_open T) (coord_smooth T) (fun i => (hy.rapid i).reg) hx,
    coord_unit hd hx,Pi.smul_apply]
  simp only [innerSum,remainder,smul_eq_mul]
  rw [← hi]
  field_simp
  ring


end Corner.Slow
