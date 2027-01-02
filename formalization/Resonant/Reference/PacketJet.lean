module
public import Resonant.Reference.Packet

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}

lemma Packet.modes (h : Packet K Y) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, Modes (Y y) := by
  induction h with
  | wave hp hv => exact Eventually.of_forall fun _ => Modes.scale _ hv
  | add _ _ hi hj => exact (hi.and hj).mono fun _ h => h.1.add h.2
  | congr _ he hi =>
    filter_upwards [hi,he x hx] with _ h e using e ▸ h

lemma Packet.dir (h : Packet K Y) (e : E N) : Packet K (pd Y e) := by
  induction h with
  | @wave p A hp hv =>
    apply (Packet.wave (NormalODE.SmoothOn.dir hp e) hv).congr
    intro x hx
    filter_upwards [((hp _ hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)] with y hy
    ext t
    have ha := ((hy.differentiableAt (by simp)).hasFDerivAt.mul_const (A t)).fderiv
    exact (mul_comm _ _).trans (DFunLike.congr_fun ha e).symm
  | @add U V hu hv hi hj =>
    apply (hi.add hj).congr
    intro x hx
    filter_upwards [hu.near_reg hx 1,hv.near_reg hx 1] with y hy hz
    ext t
    have h1 := ((hy t).comp (f := fun z => (z,t)) y
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    have h2 := ((hz t).comp (f := fun z => (z,t)) y
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    exact (DFunLike.congr_fun (h1.hasFDerivAt.add h2.hasFDerivAt).fderiv e).symm
  | congr _ he hi => exact hi.congr (he.dir e)

lemma Packet.weighted (h : Packet K Y) (i : ℕ) :
    Packet K (fun y t => t^i * deriv (Y y) t) := by
  induction h with
  | @wave p A hp hv =>
    convert Packet.wave hp (hv.weighted i) using 1
    ext x t
    change t^i * deriv (p x • A) t = _
    rw [deriv_scale _ hv.diff]
    simp only [RefBuild.wave,Pi.smul_apply,smul_eq_mul]
    ring
  | @add U V hu hv hi hj =>
    apply (hi.add hj).congr
    intro x hx
    filter_upwards [hu.modes hx,hv.modes hx] with y hy hz
    ext t
    simp [deriv_sum hy.diff hz.diff,mul_add]
  | congr _ he hi =>
    apply hi.congr
    intro x hx
    filter_upwards [he _ hx] with y hy
    simp [hy]

lemma Packet.line (h : Packet K Y) (j : ℕ) : Packet K (rd Y j) := by
  induction j with
  | zero => rwa [rd_zero]
  | succ k ih =>
    rw [rd_succ]
    simpa only [pow_zero,one_mul,funext_iff] using ih.weighted 0

lemma Packet.tsecond (h : Packet K Y) : Packet K (time (E N) * rd Y 2) := by
  rw [rd_succ _ 1]
  change Packet K (fun y t => t * deriv (rd Y 1 y) t)
  simpa only [pow_one] using (h.line 1).weighted 1

lemma Packet.slow (h : Packet K Y) : Packet K (RefBuild.slow Y) :=
  Packet.sum fun _ _ => (h.dir _).dir _

lemma Packet.mixed (h : Packet K Y) (hp : Smooth K ρ) : Packet K (RefBuild.mixed ρ Y) :=
  Packet.sum fun i _ =>
    ((Packet.fixed (p := df (df ρ (axis i)) (axis i))
      ((NormalODE.SmoothOn.dir hp _).dir _)).mul (h.line 1)).add
      ((Packet.fixed (p := fun x => 2 * df ρ (axis i) x) (fun _ hx =>
        contDiffAt_const.mul (NormalODE.SmoothOn.dir hp _ _ hx))).mul ((h.line 1).dir _))

lemma Packet.at_line (h : Packet K Y) (s : ℝ) : Smooth K (fun x => Y x s) :=
  fun _ hx => h.reg.at_s hx s

lemma Packet.slope (h : Packet K Y) : Smooth K (fun x => deriv (Y x) 0) := by
  simpa only [rd,iteratedDeriv_one] using (h.line 1).at_line 0

def flux (γ ρ p : Field N) (x : E N) :=
  -(fderiv ℝ p x (gradient ρ x)) / (γ x)^2

lemma flux_reg (hg : Positive K γ) (hr : Smooth K ρ) (hp : Smooth K p) :
    Smooth K (flux γ ρ p) := by
  intro x hx
  have hgρ : ContDiffAt ℝ ∞ (gradient ρ) x :=
    (InnerProductSpace.toDual ℝ (E N)).symm.contDiff.contDiffAt.comp _
      ((hr x hx).fderiv_right (m := ∞) (by simp))
  have hu := ((hp x hx).fderiv_right (m := ∞) (by simp)).clm_apply hgρ
  exact hu.neg.div ((hg.1 x hx).pow _) (pow_ne_zero 2 (hg.2 _ hx).ne')

end Corner.RefBuild
