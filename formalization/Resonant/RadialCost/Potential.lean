module
public import Resonant.RadialCost.Moment

@[expose] public noncomputable section
namespace Corner.RadialCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row connection)
open TangentCost (trial)
variable {P Q : ℝ} {F₀ : E N → Line}

def potential (v : Normal) (d : Data N) (W : Coeff N) (h : ℝ) (y : E N) :=
  h * beta v d W y - alpha v d y

lemma pot_bound (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hw : Expansion v d D U W) :
    ∃ A > 0, ∀ h ∈ Icc (0:ℝ) 1, ∀ y ∈ D, |potential v d W h y| ≤ A := by
  obtain ⟨b,hb,he⟩ := Effective.coefficient hv hd hl hu hw
  obtain ⟨K,hK,h⟩ := RefBuild.compact_upper hd.surface_compact
    (((Surface.c2 hb).cont.abs).add (Surface.c2 (Effective.alpha_reg hd v)).cont.abs)
  refine ⟨K,hK,fun h' hh y hy => ?_⟩
  refine (abs_sub ..).trans (le_trans (add_le_add ?_ le_rfl) (h y (hl.1 hy)))
  rw [abs_mul,abs_of_nonneg hh.1,← he hy]
  exact mul_le_of_le_one_left (abs_nonneg _) hh.2

theorem diagonal_estimate (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (hw : Expansion v d D U W) (hc : Cutoff χ d.r₀ a) :
    ∃ K > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ D,
      |diagonal v d U χ h y - potential v d W h y| ≤ K*h^2 := by
  obtain ⟨B,hb⟩ := scales hd
  obtain ⟨A,hA,ha⟩ := RefBuild.compact_upper hd.surface_compact
    (Surface.c2 (Effective.alpha_reg hd v)).cont.abs
  obtain ⟨J,hJ,hj⟩ := drift_cost hv hd hc
  obtain ⟨K,hK,hk⟩ := shifts hv hd hl hu hw hc
  obtain ⟨c,_,C,_,hs⟩ := Counting.lower hd hu.1 hu.2.2.1
  let M := Major.cost v (fun t => loss a B t ^ 2)
  have hm : 0 ≤ M := ((loss_major hc.pos hb.pos).pow 2).nonneg v
  refine ⟨J+K+A*M,by positivity,?_⟩
  filter_upwards [hk,hs] with h hk hs y hy
  rw [formula hv hl hs hy hc.cut,potential]
  have he := mul_le_mul (ha _ (hl.1 hy)) (RayMoment.amount_small hv hd hc hb (hl.1 hy) hs.pos)
    (abs_nonneg _) hA.le
  rw [← abs_mul] at he
  have hg := mul_le_mul_of_nonneg_left (hj h hs.pos y (hl.1 hy)) (sq_nonneg h)
  rw [← abs_of_nonneg (sq_nonneg h),← abs_mul] at hg
  change |alpha v d y * (1 - amount v d χ h y)| ≤ A*(h^2*M) at he
  rw [abs_le] at hg he
  have ht := abs_le.mp (hk y hy)
  simp only [abs_of_nonneg (sq_nonneg h)] at hg
  rw [abs_le]
  constructor <;> linarith only [hg,ht,he]

end Corner.RadialCost
