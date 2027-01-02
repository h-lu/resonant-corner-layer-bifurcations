module
public import Resonant.PacketBounds.Frames

@[expose] public noncomputable section
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds
variable {Λ : ι → ℝ} {E₀ : ι → Fin k → Packet r} {X : ι → Corner.E k}
variable {D : Cylinder} {V : Strip.Field} {p : Strip.Plane}
variable {I : ι → Set ℝ} {d : Fin k → Packet r} {J : ι → Fin k → Packet r}


def source (M : Fin r → Cylinder) (h : ℝ) (e : Fin k → Packet r) (x : Corner.E k) :=
  packetSquare M h (packetSum e x)

def Gap (v : Normal) (M : Fin r → Cylinder) (h t : ℝ) (A : Set ℝ) :=
  ∀ l u, MMode v M h l u → |l| ≤ h^t → l ∈ A

lemma inverse_mass (P : Packets.System v M h) (hh : 0 < h) (hf : MFrame v M h A e)
    (hg : Gap v M h t A) (hu : ModelInverseSquare v M h e x u) :
    ‖packetPair u u‖ ≤ (h^t)⁻¹ * (h^t)⁻¹ *
      ‖packetPair (source M h e x) (source M h e x)‖ := by
  have ht := Real.rpow_pos_of_pos hh t
  have hw : RealPacket M (source M h e x) := square_real P.valid (Packets.combination hf.2.1 x)
  have he := PacketGap.inverse_bound P hf hu.1 hw hu.2.1 hu.2.2 ht.le hg
  rw [Real.norm_of_nonneg (PacketGap.positive_mass P.S hu.1),← mul_inv,
    ← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm,← sq]
  exact he.trans (Real.le_norm_self _)

theorem Control.inverse (H : Control v M S)
    (hf : ∀ᶠ i in R.l, MFrame v M (R.h i) (I i) (E₀ i))
    (hg : ∀ᶠ i in R.l, Gap v M (R.h i) t (I i))
    (he : ∀ j, Tame R M (fun i => E₀ i j)) (hx : ∀ j, Cost R false (fun i => X i j)) :
    let F := fun i => source M (R.h i) (E₀ i) (X i)
    Tame R M F ∧ ∃ U : ι → Packet r, Tame R M U ∧
      ∀ᶠ i in R.l, ModelInverseSquare v M (R.h i) (E₀ i) (X i) (U i) ∧
        PacketGap.Residual v M (R.h i) 0 (U i) (Packets.project (E₀ i) (F i)) := by
  intro F
  have hw : Tame R M F := H.square (Tame.combine he hx)
  have hh : ∀ᶠ i in R.l, ∃ u, ∃ _ : Unit,
      ModelInverseSquare v M (R.h i) (E₀ i) (X i) u := by
    filter_upwards [hf,hg,H.systems R,R.pos] with i hi hj ⟨P⟩ hp
    have hz : CoversNull v M (R.h i) (I i) := fun w h =>
      hj _ w h (by rw [abs_zero]; exact (Real.rpow_pos_of_pos hp t).le)
    obtain ⟨u,hu,_⟩ := P.inverse hi hz (X i)
    exact ⟨u,(),hu⟩
  obtain ⟨U,_,hu⟩ := ReverseTransfer.select₂ hh
  have hr : ∀ᶠ i in R.l, PacketGap.Residual v M (R.h i) 0 (U i) (Packets.project (E₀ i) (F i)) := by
    filter_upwards [hf,hu,H.systems R,hw.real] with i hi hj ⟨P⟩ hk
    exact PacketGap.projected_rhs P hi hj.1 hk hj.2.1 hj.2.2
  refine ⟨hw,U,H.residual (B := fun _ => 0) (hu.mono fun _ hi => hi.1)
    (Tame.project he hw S) hr (a := 0) le_rfl (Eventually.of_forall fun _ => by simp) ?_,hu.and hr⟩
  have hi := RankOne.inv_power R t
  apply Cost.of_le (R := R) (b := false) (A := fun i =>
    (R.h i ^ t)⁻¹ * (R.h i ^ t)⁻¹ * ‖packetPair (F i) (F i)‖) ?_ ?_
  · have hb : Growth R (fun i => ‖(R.h i ^ t)⁻¹ * (R.h i ^ t)⁻¹‖) := hi.mul hi
    have hm : Growth R (fun i => ‖packetPair (F i) (F i)‖) := hw.mass
    apply grow_le (hb.mul hm R.scale)
    · exact R.pos.mono fun i hp => by positivity
    exact Eventually.of_forall fun _ => mul_le_mul_of_nonneg_right (Real.le_norm_self _)
      (norm_nonneg _)
  filter_upwards [hf,hg,H.systems R,R.pos,hu] with i hi hj ⟨P⟩ hp hk
  exact inverse_mass P hp hi hj hk

end Corner.PacketBounds
