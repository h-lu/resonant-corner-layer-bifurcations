module
public import Resonant.ShellPerturb.Entry

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}


structure OnDegree (l : ℕ) (q : Field N) : Prop where
  solid : Solid l q
  normalized : br q q = 1

lemma zonal_unit (hy : Zonal N l Y) : OnDegree l Y := by
  refine ⟨⟨hy.1,hy.2.1,hy.2.2.1⟩,?_⟩
  simpa only [br,ShellPolar.avg,Pi.mul_apply,sq] using hy.2.2.2.2.1

lemma OnDegree.mode (hq : OnDegree l q) (S : System N h u f δ) :
    Mode (shell N) h u (S.val l) (angularLift (S.state l) q) :=
  S.mode hq.solid hq.normalized

lemma Approx.pair (S : System N h u f δ)
    (ha : Approx (shell N) h u (S.val l) ε ψ (angularLift (S.state l) q) a)
    (hq : OnDegree l q) (hw : OnDegree l w) :
    Pairing (shell N) ψ (angularLift (S.state l) w) = a * br w q := by
  rw [ha.exact_pair _ (hw.mode S),lift_inner S hq.solid hw.solid,br_comm]

def MatrixBound (l : ℕ) (q : Field N) (t s E : ℝ) :=
  ∀ w, OnDegree l w → |t*br w q - s*quad w q| ≤ E

lemma matrix (T : Ready p k U R C h) (hd : Geometry ((shell N).mean p))
    (hu : ClassicalField ((shell N).mean p) (U h)) (S : System N h (R h) f δ)
    (hl : S.val l ≤ 1) (hm : Mode ((shell N).mean p) h (U h) b ψ)
    (hq : OnDegree l q) (hε : ε ≤ 1/2)
    (ha : Approx (shell N) h (R h) (S.val l) ε ψ (angularLift (S.state l) q) a) :
    MatrixBound l q (b-S.val l) (shift (change U R p h) (S.state l))
      (6*(C*h^(k+1))*ε + C*h^(2*k+2)) := by
  intro w hw
  have hw' := hw.mode S
  have hf := classical_cont hw'.1
  have hh := identity hd S.pos hu hm hw'
  rw [ha.pair S hq hw,mul_left_comm] at hh
  have he := estimate (geometry S.dim) T.cont (factor_cont (by have := S.dim; omega) T.cont) hf
    (classical_cont ha.mode.1) (classical_cont hm.1) (unit ha.mode) (T.base _ _ hw' hl)
    (T.error _ _ hw' hl) ha.close hε ha.near hh
  rw [compression S.dim T.cont (S.ground l).cont hw.solid.reg.continuous.continuousOn
    hq.solid.reg.continuous.continuousOn] at he
  exact he


end Corner.ShellPerturb
