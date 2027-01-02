module
public import Resonant.CylinderOp.Weak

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


def Equation (S : Scale) (M : Fin r₀ → Cylinder) (h b : ℝ) (u y : Packet r₀) :=
  ∀ i m, shifted S (M i) h (PacketBounds.offset h b m) (u i m) = y i m

lemma forward (P : Packets.System v 𝓜 h) (hs : S.L.potential = v.lower)
    (hu : RealPacket 𝓜 u₀') (hy : RealPacket 𝓜 y₀') (he : PacketGap.Residual v 𝓜 h b u₀' y₀') :
    Equation S 𝓜 h b u₀' y₀' :=
  fun i m => strong (P.valid i) hs (PacketBounds.solves P hu hy he i m)

lemma reverse (hd : ∀ i, Valid (𝓜 i) h) (hs : S.L.potential = v.lower)
    (hu : RealPacket 𝓜 u₀') (he : Equation S 𝓜 h b u₀' y₀') :
    PacketGap.Residual v 𝓜 h b u₀' y₀' := by
  intro w hw
  rw [packetForm,packetPair,packetPair,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₀ (f : Wave) : bracket 0 f = 0 := by simp [bracket,cylInt]
  have h₁ : Summable (fun m : ℤ => cylinderForm v (𝓜 i) h m.natAbs (w i m) (u₀' i m)) := by
    refine Packets.summable_on (hw i).1 fun m hm => ?_
    rw [form (hd i) hs (Packets.rapid hw i m) (Packets.rapid hu i m),hm,h₀,h₀,mul_zero,add_zero]
  have h₂ : Summable (fun m : ℤ => bracket (w i m) (u₀' i m)) :=
    Packets.summable_on (hw i).1 fun m hm => by rw [hm,h₀]
  have hx (z : ℂ) : b * z.re = ((b:ℂ)*z).re := by simp
  rw [hx,← Complex.sub_re,← tsum_mul_left,← h₁.tsum_sub (h₂.mul_left (b:ℂ))]
  apply congrArg Complex.re
  refine tsum_congr fun m => ?_
  rw [tested (hd i) hs (Packets.rapid hw i m) (Packets.rapid hu i m),he i m]

lemma add_main (hd : Valid M h) (S : Scale) (hf : rapidWave f) (hg : rapidWave g) :
    main S M h (f+g) = main S M h f + main S M h g := by
  have hp (i : Axis) : part i (f+g) = part i f + part i g := by
    fin_cases i
    · rfl
    · exact Ripple.add_z hf hg
    · exact Ripple.add_x hf hg
  have he (i : Axis) : flux S M h i (f+g) = flux S M h i f + flux S M h i g := by
    simp only [flux,hp,mul_add,Finset.sum_add_distrib]
  rw [main,he,he,he,Ripple.add_z (flux_rapid hd S _ hf) (flux_rapid hd S _ hg),
    Ripple.add_x (flux_rapid hd S _ hf) (flux_rapid hd S _ hg),main,main]
  abel

lemma smul_main (hd : Valid M h) (S : Scale) (hf : rapidWave f) (α : ℂ) :
    main S M h (α • f) = α • main S M h f := by
  have hp (i : Axis) : part i (α • f) = α • part i f := by
    fin_cases i
    · rfl
    · exact Ripple.smul_z hf _
    · exact Ripple.smul_x hf _
  have he (i : Axis) : flux S M h i (α • f) = α • flux S M h i f := by
    simp only [flux,hp,mul_smul_comm,Finset.smul_sum]
  rw [main,he,he,he,Ripple.smul_z (flux_rapid hd S _ hf),
    Ripple.smul_x (flux_rapid hd S _ hf),main,smul_sub,smul_sub]

lemma zero_main (hd : Valid M h) (S : Scale) : main S M h 0 = 0 := by
  simpa only [zero_smul] using smul_main hd S zero_rapid 0

lemma sum_main {κ : Type} {F : κ → Wave} (hd : Valid M h) (S : Scale) (T : Finset κ)
    (hf : ∀ i, rapidWave (F i)) : main S M h (∑ i ∈ T, F i) = ∑ i ∈ T, main S M h (F i) := by
  induction T using Finset.induction_on with
  | empty => simp [zero_main hd]
  | @insert k T hk ih =>
    rw [Finset.sum_insert hk,add_main hd S (hf k) (sum_rapid T (fun i _ => hf i)),
      ih,Finset.sum_insert hk]

end Corner.CylinderOp
