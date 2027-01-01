module
public import Resonant.Outside.Classical
public import Resonant.Outside.Index

/-! A strictly positive upper displacement suffices for the existence of
a second solution with exact index one. The sharp inequality will be used
again for the estimate as h tends to zero. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}

structure Upper (d : Data N) (h c C : ℝ) (U : Field N) : Prop where
  solves : Solves d h U
  cp : 0 < c
  Cp : 0 < C
  lower : ∀ x ∈ d.closed, c*h ≤ U x - d.p x
  upper : ∀ x ∈ d.closed, U x - d.p x ≤ C*(h+|d.q x|)

namespace Upper
variable (s : Upper d h c C U)
include s

lemma pos : 0 < h := s.solves.1
lemma classical : ClassicalField d U := s.solves.2.1

lemma smooth (hd : Geometry d) (x) (hx : x ∈ d.closed) :
    ContDiffAt ℝ 1 (fun y => 2*(U y - d.p y)) x :=
  contDiffAt_const.mul (((s.classical.1 _ hx).of_le (by decide)).sub
    ((hd.mean_smooth _ hx).of_le (by simp)))

def op (hd : Geometry d) : Operator hd where
  k := h^3
  V := fun x => 2*(U x - d.p x)
  δ := 2*(c*h)
  kp := pow_pos s.pos _
  dp := mul_pos two_pos (mul_pos s.cp s.pos)
  cont := fun x hx => (s.smooth hd x hx).continuousAt.continuousWithinAt
  gap := fun _ hx => mul_le_mul_of_nonneg_left (s.lower _ hx) two_pos.le

lemma solves_second (hv : ClassicalField d v)
    (he : ∀ x ∈ d.Ω, h^3 * Lap v x = 2*(U x-d.p x)*v x-(v x)^2) :
    Solves d h (U-v) := by
  refine ⟨s.pos,sub_classical s.classical hv,?_⟩
  intro x hx
  have hU := s.solves.2.2 x hx
  rw [F,Lap,(s.classical.1 _ (subset_closure hx)).laplacian_sub (hv.1 _ (subset_closure hx)),
    Pi.sub_apply]
  rw [F,Lap] at hU
  have hx' := he x hx
  unfold Lap at hx'
  linarith only [hU,hx']

lemma setup (hd : Geometry d) (hv : ClassicalField d v) :
    Setup d (fun _ => U-v) h 1 1 :=
  ⟨hd,s.pos,(sub_classical s.classical hv).1,fun _ _ => contDiffAt_const,
    fun _ _ => one_pos,one_pos⟩

lemma form_shift (T : Embedding hd) (hv : ClassicalField d v) (hr : Represents z (fieldJet v))
    (w : Space hd) :
    h * (s.setup hd hv).Q w w = (s.op hd).form w w - 2*mixed w z := by
  let p := s.setup hd hv
  have hw := Lp.memLp (J hd w)
  have he := p.pot_ae (rep w) (rep w)
  change ⟪_,_⟫ = ∫ x in d.Ω, Z _ _ _ x * W1p.value w x * W1p.value w x at he
  rw [← J_val (hd := hd) w] at he
  change h * p.Q w w = _
  rw [p.Q_apply,he,(s.op hd).eval,mixed,mul_add,← integral_const_mul,← integral_const_mul,
    add_sub_assoc]
  congr 1
  · change h * (h ^ 2 * _) = h^3 * _
    ring
  rw [← integral_sub ((s.op hd).int w w) ((integrable_mixed T w z).const_mul 2)]
  apply integral_congr_ae
  filter_upwards [val hr] with x hx
  change h*(2*(U x-v x-d.p x)/h * J hd w x * J hd w x) =
    2*(U x-d.p x)*J hd w x*J hd w x - 2*((J hd w x)^2*J hd z x)
  rw [hx]
  have := s.pos
  field_simp; ring

lemma count_one (T : Embedding hd) (hz : Maximizer (s.op hd).energy z)
    (hv : ClassicalField d v) (hr : Represents z (fieldJet v)) :
    Count d h (U-v) (Iio 0) 1 := by
  refine index (s.setup hd hv) (z := z) ?_ ((s.op hd).form z) ?_
  · apply neg_of_mul_neg_right _ s.pos.le
    rw [s.form_shift T hv hr,← hz.equation T]
    have h : 0 < (s.op hd).form z z := hz.energy.symm ▸ hz.pos
    linarith
  · intro w hw
    apply nonneg_of_mul_nonneg_right _ s.pos
    rw [s.form_shift T hv hr,sub_nonneg]
    exact (hz.pair T w).2 hw

lemma second (hd : Geometry d) (hN : N ≤ 5) :
    ∃ v : Field N, ClassicalField d v ∧ (∀ x ∈ d.closed, 0 ≤ v x) ∧
      Solves d h (U-v) ∧ Count d h (U-v) (Iio 0) 1 ∧
      ∀ w : Space hd, cube d v * objective w ^ 2 ≤ (s.op hd).form w w ^ 3 := by
  obtain ⟨L,hL,hv⟩ := compact_third hd hN
  let T : Embedding hd := ⟨L,hL,hv⟩
  obtain ⟨z,hz⟩ := maximize (s.op hd) T
  obtain ⟨v,hg,hr,hp,he⟩ := hz.realize T (s.smooth hd)
  refine ⟨v,hg,hp,s.solves_second hg he,s.count_one T hz hg hr,?_⟩
  rw [← objective_eq hr]
  exact hz.sharp

end Upper
end Corner.Outside
