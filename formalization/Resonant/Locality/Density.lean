module
public import Resonant.Locality.Agree

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


def factor (d : Data N) (U : Family N) (h : ℝ) (x : E N) :=
  Virial.drift d U h x - 2*Z d U h x

def density (d : Data N) (U : Family N) (h : ℝ) (u : Field N) (x : E N) :=
  factor d U h x * u x * u x

lemma density_int (hd : Geometry d) (hr : Virial.Regular d U h) (hm : ClassicalField d u) :
    IntegrableOn (density d U h u) d.Ω := by
  have hz : ContinuousOn (Z d U h) d.closed :=
    fun _ hx => (hr.space hx).continuousAt.continuousWithinAt
  exact Counting.int hd (((hr.drift_cont.sub (continuousOn_const.mul hz)).mul
    (classical_cont hm)).mul (classical_cont hm))

lemma speed_density (hd : Geometry d) (hh : 0 < h) (hr : Virial.Regular d U h)
    (hm : Mode d h (U h) a φ) :
    speedForm d U h φ = 2*a + ∫ x in d.Ω, density d U h φ x := by
  calc
    _ = ∫ x in d.Ω, (2*a * (φ x)^2 + density d U h φ x) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
      rw [Virial.speed_point hh hr hm hx,Virial.weak,density,factor,real_inner_self_eq_norm_sq]
      ring
    _ = _ := by
      have hi : IntegrableOn (fun x => φ x ^ 2) d.Ω :=
        Counting.int hd ((classical_cont hm.1).pow _)
      rw [integral_add (hi.const_mul (2*a)) (density_int hd hr hm.1),integral_const_mul,
        Counting.normalized hm,mul_one]

lemma factor_cost (B : Base N) (hT : T ⊆ B.d.closed) (hw : Weights B.d U) (R : Regime ι) :
    Cost (onSet R T) false (eval (factor B.d U ∘ R.h)) := by
  obtain ⟨h₁,h₂⟩ := outer_z B hT hw R
  exact h₂.sub (h₁.mul_left (Cost.const _ (2:ℝ)))

lemma finite_vol (hd : Geometry d) (hT : T ⊆ d.Ω) : volume T < ⊤ :=
  lt_of_le_of_lt (measure_mono (hT.trans subset_closure)) hd.compact.measure_lt_top

namespace Wave
variable (M : Wave R v B D U F S a α Y)
include M

lemma far_density (hr : 0 < r) :
    Cost R true (fun i => ∫ x in B.d.Ω \ band B.d D r, density B.d U (R.h i) (Y i) x) := by
  let T := B.d.Ω \ band B.d D r
  have ht : T ⊆ B.d.closed := sdiff_subset.trans subset_closure
  have he : FlatOnSet R (fun _ => T) Y :=
    fun K => (M.off hr K).mono fun _ hi _ hx => hi _ ⟨subset_closure hx.1,hx.2⟩
  have hv := point_cost ht M.read M.cost
  have hg := factor_cost B ht M.site.ref.2.2.1 R
  exact flat_integral (finite_vol B.ok sdiff_subset) (flat_iff.mpr
    (((flat_iff.mp he).mul_left hg).mul hv))

end Wave

end Corner.Locality
