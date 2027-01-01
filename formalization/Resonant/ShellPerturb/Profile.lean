module
public import Resonant.ShellPerturb.Approx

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


lemma pair_congr (hd : Geometry d) (hu : Same d u p) (hw : Same d w q) :
    Pairing d u w = Pairing d p q :=
  setIntegral_congr_fun hd.isOpen.measurableSet fun _ hx =>
    congrArg₂ (· * ·) (hu (subset_closure hx)) (hw (subset_closure hx))

lemma lift_inner (S : System N h u f δ) (hq : Solid l q) (hw : Solid l w) :
    Pairing (shell N) (angularLift (S.state l) q) (angularLift (S.state l) w) = br q w := by
  rw [lift_pair S.dim (S.ground l).cont (S.ground l).cont
    hq.reg.continuous.continuousOn hw.reg.continuous.continuousOn,(S.ground l).unit,one_mul]

lemma Approx.degree (S : System N h u f δ) (hl : S.val l < δ)
    (ha : Approx (shell N) h u (S.val l) ε ψ φ a) :
    ∃ q, Solid l q ∧ br q q = 1 ∧ Approx (shell N) h u (S.val l) ε ψ (angularLift (S.state l) q) a := by
  obtain ⟨q,hq,hφ⟩ := S.representation hl ha.mode
  have hd := geometry S.dim
  have hu := ha.mode.2.1
  rw [pair_congr hd hφ hφ,lift_inner S hq hq] at hu
  refine ⟨q,hq,hu,S.mode hq hu,ha.near,?_,fun w hw => ?_⟩
  · have he : Same (shell N) (ψ-φ) (ψ-angularLift (S.state l) q) :=
      fun _ hx => congrArg (_ - ·) (hφ hx)
    rw [norm₂,← pair_congr hd he he]
    exact ha.close
  rw [ha.exact_pair _ hw,pair_congr hd hφ (show Same (shell N) w w from fun _ _ => rfl)]

lemma profile (T : Ready p k U R C h) (S : System N h (R h) f δ)
    (hl : S.val l < δ) (hm : Mode ((shell N).mean p) h (U h) b ψ) (hb : b ≤ 1)
    (hr : 0 < r) (hs : C*h^(k+1) ≤ r*ε) (he : ε < 1)
    (hg : ∀ c, Level (shell N) h (R h) c → c ≠ S.val l → r ≤ |c-b|) :
    ∃ q a, Solid l q ∧ br q q = 1 ∧
      Approx (shell N) h (R h) (S.val l) ε ψ (angularLift (S.state l) q) a := by
  obtain ⟨A⟩ := resolution (RadialGround.base N S.dim) S.pos S.regular
  obtain ⟨φ,a,ha⟩ := approximate A (T.from_seed A hm hb) hm.2.1 hr hs he hg
  obtain ⟨q,hq,hu,hv⟩ := Approx.degree S hl ha
  exact ⟨q,a,hq,hu,hv⟩


end Corner.ShellPerturb
