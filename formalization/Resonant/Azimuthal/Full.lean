module
public import Resonant.Azimuthal.Flux

@[expose] public noncomputable section
namespace Corner.Azimuthal
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Meridian.Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}

def principal (S : Meridian.Scale) (M : Cylinder) (h : ℝ) (F : CylinderOp.Space) :=
  current S M h 0 F - jet 1 (current S M h 1 F) - jet 2 (current S M h 2 F)

lemma principal_smooth (hd : Strip.Valid M h) (hf : ContDiff ℝ ∞ F)
    (S : Meridian.Scale) : ContDiff ℝ ∞ (principal S M h F) :=
  ((current_smooth hd hf S 0).sub (jet_smooth (current_smooth hd hf S 1) 1)).sub
    (jet_smooth (current_smooth hd hf S 2) 2)

lemma principal_read (hd : Strip.Valid M h) (hf : ContDiff ℝ ∞ F)
    (S : Meridian.Scale) (m : ℤ) :
    read (principal S M h F) m = main S M h (read F m) := by
  have hc := current_smooth hd hf S
  have he : ContDiff ℝ ∞ (current S M h 0 F - jet 1 (current S M h 1 F)) :=
    (hc 0).sub (jet_smooth (hc 1) 1)
  rw [principal,sub_read he (jet_smooth (hc 2) 2),
    sub_read (hc 0) (jet_smooth (hc 1) 1),jet_read (hc 2),jet_read (hc 1),
    current_read hf,current_read hf,current_read hf]
  rfl

lemma decomposed (S : Meridian.Scale) (M : Cylinder) (h b : ℝ) (F : CylinderOp.Space) :
    full S M h b F = principal S M h F - (h:ℂ)^2 • angle F - (b:ℂ) • F := rfl

lemma full_smooth (hd : Strip.Valid M h) (hf : ContDiff ℝ ∞ F)
    (S : Meridian.Scale) (b : ℝ) : ContDiff ℝ ∞ (full S M h b F) := by
  have ha : ContDiff ℝ ∞ (angle F) := az_smooth (az_smooth hf)
  rw [decomposed]
  exact ((principal_smooth hd hf S).sub (contDiff_const.smul ha)).sub (contDiff_const.smul hf)

theorem full_read (hd : Strip.Valid M h) (hf : ContDiff ℝ ∞ F)
    (hp : ∀ z x, Function.Periodic (fun t => F (z,x,t)) period)
    (S : Meridian.Scale) (b : ℝ) (m : ℤ) :
    read (full S M h b F) m =
      shifted S M h (PacketBounds.offset h b m) (read F m) := by
  have ha : ContDiff ℝ ∞ (angle F) := az_smooth (az_smooth hf)
  have ht := principal_smooth hd hf S
  have hu : ContDiff ℝ ∞ ((h:ℂ)^2 • angle F) := contDiff_const.smul ha
  have hv : ContDiff ℝ ∞ ((b:ℂ) • F) := contDiff_const.smul hf
  have he : ContDiff ℝ ∞ (principal S M h F - (h:ℂ)^2 • angle F) := ht.sub hu
  rw [decomposed,sub_read he hv,sub_read ht hu,smul_read,
    smul_read,principal_read hd hf,read_angle hf hp,shifted,PacketBounds.offset,mul_pow,
    Packets.frequency_eq]
  funext z x
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

end Corner.Azimuthal
