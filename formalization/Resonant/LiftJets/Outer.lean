module
public import Resonant.LiftJets.Sum

@[expose] public noncomputable section
namespace Corner.LiftJets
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

def Outer (R : Regime ι) (w : ι → Slot) :=
  ∀ᶠ i in R.l, Rlog (R.h i) / 2 ≤ |(w i).1|

lemma outer_wave (hm : ModelSmooth M) (hy : Local R₀ Y₀) (hw : Outer R₀ w₀) (n : ℕ) :
    Path R₀ w₀ true n (fun i p => Y₀ i p.1 p.2.1) := by
  have hd := hy.removed hm (c := 6) (by norm_num)
  refine (meridian hd.1.rapid ?_ w₀ n).congr ?_
  · intro k
    obtain ⟨K,hk,he⟩ := hd.sobolev k 0
    exact ⟨_,hk,he.mono fun i hi z x => (hi z x).trans (le_abs_self _)⟩
  filter_upwards [hw,R₀.down.eventually Strip.log_pos,R₀.down.eventually (Strip.valid hm)]
    with i hi hp hv
  have h : 2 * Rlog (R₀.h i) < 6 * |(w₀ i).1| := by linarith
  filter_upwards [(continuous_const.mul continuous_fst.abs).continuousAt.eventually
    (lt_mem_nhds h)] with q hq
  have hg := gate_off hv (c := 6) (p := (q.1,q.2.1)) (le_of_lt hq) (by norm_num)
  simp only [Pi.sub_apply,trim,Pi.mul_apply,Strip.asWave,hg,Complex.ofReal_zero,zero_mul,sub_zero]

theorem exterior (hm : ModelSmooth (𝓜 j)) (hu : Tame R₀ 𝓜 U₁)
    (hw : Outer R₀ w₀) (n : ℕ) :
    Path R₀ w₀ true n (fun i => values (U₁ i) j) :=
  synth hu j (outer_wave hm (hu.localize j) ((first R₀).eventually hw) n)

lemma cut_path (hm : ∀ j, ModelSmooth (𝓜 j)) (hu : Tame R₀ 𝓜 U₁)
    (hw : b₀ = true → Outer R₀ w₀) (j : Fin l) (n : ℕ) :
    Path R₀ w₀ b₀ n (fun i => cut 𝓜 (R₀.h i) (U₁ i) j) := by
  simp_rw [trim_eq]
  cases b₀
  · exact polynomial (tame_trim hm hu) _ j n
  · exact exterior (hm j) (tame_trim hm hu) (hw rfl) n

end Corner.LiftJets
