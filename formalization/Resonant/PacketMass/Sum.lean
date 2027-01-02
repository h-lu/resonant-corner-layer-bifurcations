module
public import Resonant.PacketMass.Fourier

@[expose] public noncomputable section
namespace Corner.PacketMass
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N}   {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
variable {δ₂ : Data 2} {δ₃ : Data 3} {Y₂ : ℝ → ℝ → E 2} {Y₃ : ℝ → ℝ → E 3}
  {β₂ : Field 2} {β₃ : Field 3} {L₂ : Slot → E 2} {L₃ : Slot → E 3}
  {s₂ : E 2} {s₃ : E 3} {G : Field N}
variable {u₁ u₂ : Field N} {V₁ V₂ : Fin l → Slot → ℝ} {F₁ F₂ : Slot → ℝ}
open ChartMeasure Locality
variable {W₁ : Slot → ℝ} {u : Packet l} {ξ : E n} {e : Fin n → Packet l}
  {ψ : Field N} {Λ : Fin n → Field N} {m : ℤ} {φ₀ : ℝ}
open PacketLift Meridian
variable {v w : Packet l} {J : Finset ℤ} {a₁ a₂ : Wave} {m' : ℤ}


def combined (u v : Packet l) (j : Fin l) (p : Total) : ℂ :=
  ↑((values u j * values v j) (point p))

lemma term_sum (hu : RealPacket 𝓜 u) (j : Fin l) (hj : ∀ m ∉ J, u j m = 0) (p : Total) :
    (values u j (point p):ℂ) = ∑ m ∈ J, term (u j m) m p := by
  change CylinderOp.synthesis u j (point p) = _
  rw [CylinderOp.expansion hu j hj]
  exact Finset.sum_congr rfl fun _ _ => by rw [PacketLift.harmonic]; rfl

lemma combined_eq (hu : RealPacket 𝓜 u) (hv : RealPacket 𝓜 v) (j : Fin l)
    (hj : ∀ m ∉ J, u j m = 0) (hk : ∀ m ∉ J, v j m = 0) :
    combined u v j = fun p => ∑ m ∈ J, ∑ n ∈ J, pair (u j m) (v j n) m n p := by
  funext p
  rw [combined,Pi.mul_apply,Complex.ofReal_mul]
  calc
    _ = star (values u j (point p) : ℂ) * ↑(values v j (point p)) := by simp
    _ = _ := by
      rw [term_sum hu j hj,term_sum hv j hk,star_sum,Finset.sum_mul]
      simp only [Finset.mul_sum,pair]

lemma partial_sum (hu : RealPacket 𝓜 u) (hv : RealPacket 𝓜 v) (j : Fin l)
    (hj : ∀ m ∉ J, u j m = 0) (hk : ∀ m ∉ J, v j m = 0) :
    Integrable (combined u v j) μ ∧
      (∫ p, combined u v j p ∂μ) = (period:ℂ)^2 * ∑' m, bracket (u j m) (v j m) := by
  rw [combined_eq hu hv j hj hk]
  have hi (m n) := pair_int (Packets.rapid hu j m) (Packets.rapid hv j n) m n
  have he (m) : Integrable (fun p => ∑ n ∈ J, pair (u j m) (v j n) m n p) μ :=
    integrable_finsetSum _ (fun n _ => hi m n)
  refine ⟨integrable_finsetSum _ (fun m _ => he m),?_⟩
  rw [integral_finsetSum _ (fun m _ => he m),tsum_eq_sum (s := J) (fun m hm => ?_),
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum _ (fun n _ => hi m n)]
    simp_rw [orth (Packets.rapid hu j m) (Packets.rapid hv j _)]
    simp [hm]
  · rw [hk m hm,Quartic.bracket_zero (Packets.rapid hu j m)]

lemma full (hu : RealPacket 𝓜 u) (hv : RealPacket 𝓜 v) (j : Fin l) :
    Integrable (combined u v j) μ ∧
      (∫ p, combined u v j p ∂μ) = (period:ℂ)^2 * ∑' m, bracket (u j m) (v j m) :=
  partial_sum hu hv j (J := (hu j).1.toFinset ∪ (hv j).1.toFinset)
    (fun _ h => Packets.off (hu j).1 fun he => h (Finset.mem_union_left _ he))
    (fun _ h => Packets.off (hv j).1 fun he => h (Finset.mem_union_right _ he))

lemma diagonal (hu : RealPacket 𝓜 u) (hv : RealPacket 𝓜 v) (j : Fin l) :
    mean (values u j * values v j) = (∑' m, bracket (u j m) (v j m)).re := by
  obtain ⟨hi,he⟩ := full hu hv j
  have hr : Integrable ((values u j * values v j) ∘ point) μ := hi.re
  rw [mean_eq hr,div_eq_iff (pow_ne_zero _ positive.ne')]
  have hh := congrArg Complex.re he
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  rw [mul_comm _ (period^2)]
  exact (integral_re hi).trans hh

theorem packet (hu : RealPacket 𝓜 u) (hv : RealPacket 𝓜 v) :
    mass (values u) (values v) = packetPair u v :=
  Finset.sum_congr rfl fun j _ => diagonal hu hv j


end Corner.PacketMass
