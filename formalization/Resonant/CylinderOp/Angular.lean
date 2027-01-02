module
public import Resonant.CylinderOp.Packet

@[expose] public noncomputable section
namespace Corner.CylinderOp
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {D₀ : Cylinder} {ρ σ : ℝ} {V : Matrix} {u₀ w₀ : Triple}
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {u₀' w₀' y₀' : Packet r₀}
  {i₀ : Fin r₀} {m₀ : ℤ}
variable {F₀ G₀ : JetPull.Slot → ℂ} {φ : ℝ} {q₀ : JetPull.Slot}


abbrev Space := JetPull.Slot → ℂ

def slice (F : Space) (φ : ℝ) : Wave := fun z x => F (z,x,φ)
def angle (F : Space) (q : JetPull.Slot) :=
  deriv (deriv (fun φ => F (q.1,q.2.1,φ))) q.2.2

def full (S : Scale) (M : Cylinder) (h b : ℝ) (F : Space) : Space := fun q =>
  main S M h (slice F q.2.2) q.1 q.2.1 - (h:ℂ)^2 * angle F q - (b:ℂ) * F q

def synthesis (u : Packet r₀) (j : Fin r₀) : Space :=
  fun q => (evaluatePacket u j q.1 q.2.1 q.2.2:ℂ)

lemma synth_eq (hu : RealPacket 𝓜 u₀') (i : Fin r₀) (q : JetPull.Slot) :
    synthesis u₀' i q = ∑' m : ℤ, phase (m*q.2.2) * u₀' i m q.1 q.2.1 :=
  Packets.modes_real (fun m => ((hu i).2 m).2.1) _ _ _

lemma expansion (hu : RealPacket 𝓜 u₀') (i : Fin r₀) {J : Finset ℤ}
    (hj : ∀ m ∉ J, u₀' i m = 0) (q : JetPull.Slot) :
    synthesis u₀' i q = ∑ m ∈ J, phase (m*q.2.2) * u₀' i m q.1 q.2.1 := by
  rw [synth_eq hu]
  exact tsum_eq_sum fun m hm => by simp [hj m hm]

lemma sliced (hu : RealPacket 𝓜 u₀') (i : Fin r₀) {J : Finset ℤ}
    (hj : ∀ m ∉ J, u₀' i m = 0) (φ : ℝ) :
    slice (synthesis u₀' i) φ = ∑ m ∈ J, phase (m*φ) • u₀' i m := by
  funext z x
  simp only [slice,expansion hu i hj,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma azimuthal (hu : RealPacket 𝓜 u₀') (i : Fin r₀) {J : Finset ℤ}
    (hj : ∀ m ∉ J, u₀' i m = 0) (q : JetPull.Slot) :
    angle (synthesis u₀' i) q = ∑ m ∈ J,
      -((m:ℂ)^2) * phase (m*q.2.2) * u₀' i m q.1 q.2.1 := by
  have ht (m : ℤ) (φ : ℝ) : HasDerivAt (fun t => phase (m*t))
      (Complex.I * (m:ℂ) * phase (m*φ)) φ := by
    simpa only [Complex.ofReal_intCast] using Orbit.phase_deriv m φ
  let A := fun m => u₀' i m q.1 q.2.1
  have he : deriv (fun φ => synthesis u₀' i (q.1,q.2.1,φ)) = fun φ =>
      ∑ m ∈ J, Complex.I * (m:ℂ) * phase (m*φ) * A m := by
    funext φ
    simp only [expansion hu i hj]
    exact (HasDerivAt.fun_sum (fun m _ => (ht m φ).mul_const (A m))).deriv
  rw [angle,he,(HasDerivAt.fun_sum (u := J) (fun m _ =>
    ((ht m q.2.2).const_mul (Complex.I*(m:ℂ))).mul_const (A m))).deriv]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only [A]
  linear_combination (m:ℂ)^2 * phase (m*q.2.2) * u₀' i m q.1 q.2.1 * Complex.I_sq

lemma full_eq (hd : Valid (𝓜 i₀) h) (S : Scale) (hu : RealPacket 𝓜 u₀') {J : Finset ℤ}
    (hj : ∀ m ∉ J, u₀' i₀ m = 0) (q : JetPull.Slot) (b : ℝ) :
    full S (𝓜 i₀) h b (synthesis u₀' i₀) q = ∑ m ∈ J, phase (m*q.2.2) *
      shifted S (𝓜 i₀) h (PacketBounds.offset h b m) (u₀' i₀ m) q.1 q.2.1 := by
  have hr (m : ℤ) := Packets.rapid hu i₀ m
  have he (m : ℤ) := smul_rapid (hr m) (phase (m*q.2.2))
  rw [full,sliced hu i₀ hj,sum_main hd S J he,azimuthal hu i₀ hj,expansion hu i₀ hj]
  simp only [Finset.sum_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_main hd S (hr m),shifted,PacketBounds.offset,mul_pow,Packets.frequency_eq]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  push_cast
  ring

lemma Equation.full (he : Equation S 𝓜 h b u₀' y₀') (hd : ∀ j, Valid (𝓜 j) h)
    (hu : RealPacket 𝓜 u₀') (hy : RealPacket 𝓜 y₀') (i : Fin r₀) :
    CylinderOp.full S (𝓜 i) h b (synthesis u₀' i) = synthesis y₀' i := by
  let J := (hu i).1.toFinset ∪ (hy i).1.toFinset
  have ha : ∀ m ∉ J, u₀' i m = 0 := fun m hm =>
    Packets.off (hu i).1 fun h => hm (Finset.mem_union_left _ h)
  have hb : ∀ m ∉ J, y₀' i m = 0 := fun m hm =>
    Packets.off (hy i).1 fun h => hm (Finset.mem_union_right _ h)
  funext q
  rw [full_eq (hd i) S hu ha,expansion hy i hb]
  exact Finset.sum_congr rfl fun m _ => by rw [he i m]

end Corner.CylinderOp
