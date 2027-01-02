module
public import Resonant.PulseScale.Inverse
public import Resonant.PulseBase.Baseline

@[expose] public noncomputable section
namespace Corner.PulseScale
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open  RefBuild NormalODE
variable {N i j k n l : ℕ} {d : Data N} {x y z : E N} {v : Normal}
  {D E' K O S : Set (E N)} {p q ρ φ : Field N} {A B W : Coeff N}
  {U V F : Family N} {h t a b s r : ℝ} {χ χb : Line}
  {Y Z : E N → Line}
variable {f g u w : Family N} {o : Option (Fin N)} {c C : ℝ} {m : ℤ}
open Outside Physical PulseBase
variable {T : Collar d} {L : Layout d}

/-- A compact piece of the nonnegative side including possible zero points. -/
structure Zone (T : Collar d) (K : Set (E N)) : Prop where
  compact : IsCompact K
  band : K ⊆ RefBuild.band d
  sign : ∀ x ∈ K, 0 ≤ T.ρ x

lemma Zone.inside (hz : Zone T K) : K ⊆ region T := hz.band.trans (band_region T)

lemma Zone.size (hz : Zone T K) : Size K 0 (fixed T.ρ) :=
  (fixed_est hz.compact fun _ hx => coord_smooth T _ (hz.inside hx)).size

def denom (d : Data N) : Family N := fun h x => 2 * (d.q x + h)

lemma Zone.nonneg (hz : Zone T K) (hd : Geometry d) (hx : x ∈ K) : 0 ≤ d.q x := by
  rw [ratio_mul hd (hz.inside hx)]
  exact mul_nonneg ((ratio_pos hd T).2 _ (hz.inside hx)).le (hz.sign _ hx)

lemma Zone.denom_pos (hz : Zone T K) (hd : Geometry d) (hh : 0 < h) (hx : x ∈ K) :
    0 < denom d h x :=
  mul_pos two_pos (add_pos_of_nonneg_of_pos (hz.nonneg hd hx) hh)

lemma Zone.denom_slow (hz : Zone T K) (hd : Geometry d) : Slow K T.ρ 0 (denom d)⁻¹ := by
  have hq := fixed_est hz.compact (p := d.q) fun _ hx => hd.gap_smooth _ (hz.band hx).1
  have hf : Slow K T.ρ 0 (denom d) := of_est ((const_est K 0 2).times
    (hq.add ((id_est K 0).lower zero_le_one)) (by norm_num))
  refine hf.inverse hz.size (small.mono fun _ hh _ hx => (hz.denom_pos hd hh.1 hx).ne') ?_
  obtain ⟨c,hc,hb⟩ := compact_lower hz.compact (p := ratio T)
    (fun _ hx => (ratio_smooth hd T _ (hz.inside hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (ratio_pos hd T).2 _ (hz.inside hx))
  refine ⟨1,c⁻¹,inv_pos.mpr hc,?_⟩
  filter_upwards [small] with h hh x hx
  have ht := hz.denom_pos hd hh.1 hx
  rw [pow_one,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,Pi.inv_apply,abs_mul,
    show fixed T.ρ h x = T.ρ x from rfl,abs_of_nonneg (hz.sign _ hx),abs_inv,
    abs_of_pos ht,Real.rpow_zero,mul_one,← div_eq_mul_inv,← one_div]
  apply (div_le_div_iff₀ ht hc).mpr
  unfold denom
  rw [ratio_mul hd (hz.inside hx)]
  nlinarith [hz.sign x hx,hb x hx,hh.1]


end Corner.PulseScale
