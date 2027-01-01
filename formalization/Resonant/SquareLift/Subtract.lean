module
public import Resonant.LiftError.Uniform

@[expose] public noncomputable section
namespace Corner.SquareLift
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
open ChartMeasure
variable {W₁ : Slot → ℝ} {u : Packet l} {ξ : E n} {e : Fin n → Packet l}
  {ψ : Field N} {Λ : Fin n → Field N} {m : ℤ} {φ₀ : ℝ}
open PacketLift Meridian
variable {v w : Packet l} {J : Finset ℤ} {a₁ a₂ : Wave} {m' : ℤ}
open PacketBounds ModelTail
variable {U₁ U₂ : ι → Packet l} {C : ℝ}
variable {g₁ g₂ : ι → Field N}
open PacketMass
variable {a₀ : ι → ℝ} {Y₀ : ι → Wave} {q₀ : ι → Slot} {d₀ : ι × ℤ → Slot → ℂ}
open LiftJets
variable {y₁ : ι → E N}
open Coverage
variable {P₁ : ι → Prop} {r₁ : ι → Z₀}
open LiftError
variable {W₂ : ι → Packet l} {g₃ : ι → Field N}

lemma sub_values (hu : RealPacket 𝓜 u) (hv : RealPacket 𝓜 v)
    (j : Fin l) (p : Slot) : values (u - v) j p = values u j p - values v j p := by
  have he (w : Packet l) (hw : RealPacket 𝓜 w) :
      Summable (fun m : ℤ => phase (m*p.2.2) * w j m p.1 p.2.1) :=
    Packets.summable_on (hw j).1 fun m hm => by simp [hm]
  simp only [values,evaluatePacket,Pi.sub_apply,mul_sub,(he u hu).tsum_sub (he v hv),Complex.sub_re]

lemma sub_cutoff (hu : RealPacket 𝓜 u) (hv : RealPacket 𝓜 v)
    (hf : CutoffLift δ Γ P₀ 𝓜 h u u₁) (hg : CutoffLift δ Γ P₀ 𝓜 h v u₂) :
    CutoffLift δ Γ P₀ 𝓜 h (u - v) (u₁ - u₂) := by
  refine ⟨fun _ hx => (hf.1 _ hx).sub (hg.1 _ hx),fun _ hx => ?_,fun j x φ t ht => ?_⟩
  · rw [Pi.sub_apply,hf.2.1 hx,hg.2.1 hx,sub_self]
    rfl
  · rw [Pi.sub_apply,hf.2.2 _ _ _ _ ht,hg.2.2 _ _ _ _ ht]
    have he (z : ℝ) := sub_values hu hv j (z,x,φ)
    unfold values at he
    simp only [he,mul_sub,sub_div]

def remainder (𝓜 : Fin l → Cylinder) (h : ℝ) (v : Packet l) :=
  trimmed 𝓜 h v - trimmed 𝓜 h (trimmed 𝓜 h v)

lemma tail (hm : ∀ j, ModelSmooth (𝓜 j)) (hv : Tame R₀ 𝓜 U₂)
    (j : Fin l) (w : ι → Slot) (n : ℕ) :
    Path R₀ w true n (fun i => values (remainder 𝓜 (R₀.h i) (U₂ i)) j) := by
  have ht := tame_trim hm hv
  exact negligible (ht.sub (tame_trim hm ht)) w j
    ((ht.localize j).removed (hm j) (c := 2) (by norm_num)) n

def difference (β f g : Field N) : Field N := fun x => g x - β x ^ 2 * (f x)^2

lemma formula (H : Ready ν δ Γ U P₀ 𝓜 β ε h)
    (hf : Raised δ Γ P₀ 𝓜 ε h u u₁)
    (hg : Raised δ Γ P₀ 𝓜 ε h (packetSquare 𝓜 h u) u₂) (j : Fin l) (hp : |p.1| < ε) :
    difference β u₁ u₂ (tube δ (P₀ j) p) =
      values (remainder 𝓜 h (packetSquare 𝓜 h u)) j (compress (𝓜 j) h p) *
        ((𝓜 j).U p.1 p.2.1)⁻¹ := by
  have hd := fun k => (H.fits k).valid
  have hv := PacketMass.real hd hg.real
  have hc := hf.transform.multiply (H.fits j) hp
  rw [PacketMass.squared hf.real] at hc
  rw [remainder,sub_values hv (PacketMass.real hd hv),hc,← trim_eq,hg.transform.chart _ _ hp,
    difference,← mul_sub,mul_comm _ ((𝓜 j).U p.1 p.2.1)⁻¹,← mul_assoc,
    inv_mul_cancel₀ ((H.fits j).unit hp.le p.2.1).ne',one_mul]

end Corner.SquareLift
