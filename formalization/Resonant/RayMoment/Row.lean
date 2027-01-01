module
public import Resonant.RayMoment.Tilt

@[expose] public noncomputable section
namespace Corner.RayMoment
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}

structure Row (v : Normal) (T : Collar d) (χ : Line) (K h : ℝ) (y : E N) : Prop where
  cal : Calibrated v
  geom : Geometry d
  base : y ∈ d.surface
  cut : Cut χ d.r₀
  small : 0 < h
  large : 1 ≤ K
  metric : SliceForm.MetricBound T K
  amount_lo : 1/2 ≤ amount v d χ h y
  amount_hi : amount v d χ h y ≤ 1
  close : 1 - amount v d χ h y ≤ K * h^2
  odd : (∫ t in window d, t * shape v d χ h y t ^ 2) = 0
  second : (∫ r in window d, r^2 * shape v d χ h y r ^ 2) ≤ K * h^2
  leftB : Sized d (fun r => ‖left v d χ h y r‖) K
  rightB : Sized d (fun r => ‖right v d χ h y r‖) K
  cost : ∀ e, |tilt v d χ h y e| ≤ K * h * ‖e‖

lemma rows (hv : Calibrated v) (hd : Geometry d) (T : Collar d)
    (hc : Cutoff χ d.r₀ a) (he : Function.Even χ) :
    ∃ K ≥ 1, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, Row v T χ K h y := by
  obtain ⟨B,hb⟩ := scales hd
  obtain ⟨C,hm⟩ := SliceForm.metric_bound hd T
  obtain ⟨A,_,ha⟩ := grad_amount hv hd hc
  obtain ⟨L,_,hl⟩ := SliceForm.both hv hd hc
  obtain ⟨J,hj⟩ := regular hd
  let R := A/2 + J * Major.cost v (fun t => weight B t ^ 1)
  let M := Major.cost v (fun t => loss a B t ^ 2)
  let P := Major.cost v (fun t => weight B t ^ 2)
  let K := max 1 (max C (max L (max M (max P R))))
  have hK : 1 ≤ K ∧ C ≤ K ∧ L ≤ K ∧ M ≤ K ∧ P ≤ K ∧ R ≤ K := by
    simpa only [K,max_le_iff] using (le_refl K)
  obtain ⟨k1,k2,k3,k4,k5,k6⟩ := hK
  refine ⟨K,k1,?_⟩
  filter_upwards [uniform_amount hv hd hc,self_mem_nhdsWithin] with h hh hp y hy
  have ht := hl h hp _ hy
  refine ⟨hv,hd,hy,hc.cut,hp,k1,⟨hm.pos.trans_le k2,
    fun _ hz => (hm.normal _ hz).trans k2,fun _ hx => (hm.base _ hx).trans k2⟩,
    hh _ hy,amount_le hv hd hc hy hp,?_,first hv hc.cut he y h,?_,
    ht.1.mono k3,ht.2.mono k3,fun e => ?_⟩
  · rw [mul_comm K]
    exact ((le_abs_self _).trans (amount_small hv hd hc hb hy hp)).trans
      (mul_le_mul_of_nonneg_left k4 (sq_nonneg _))
  · have hh' := moments hv hd hc hb hy hp 2
    simp only [sq_abs] at hh'
    rw [mul_comm K]
    exact hh'.trans (mul_le_mul_of_nonneg_left k5 (sq_nonneg _))
  · exact (tilt_bound hv hd hc hj hb hy hp (ha h hp y hy) e).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k6
        (show 0 < h from hp).le) (norm_nonneg _))

end Corner.RayMoment
