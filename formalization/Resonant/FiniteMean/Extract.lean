module
public import Resonant.FiniteMean.Rule
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

variable {Q : Request N} {Ψ₀ : ℕ → Field N} {I : ℕ → ℕ} {l₀ : ℕ → ℝ} {d₀ J₂ : ℝ}
  {A₀ W : Past N}

def History (v : Normal) (d : Data N) (D : Set (E N)) (V : Family N) (p : Pulses N)
    (A₀ W : Past N) :=
  ∀ i, Realized v d D V (prefixMap p i) i (3*(p.J+i)) (p.H i) (A₀ i) (W i)

lemma selected_rule (hd : Geometry d) (hl : Label d D) (hh : Down H)
    (ht : Radii d χ₁ χ₂ a b) (A : Frame d D ρ) (hi : StrictMono I)
    (hq : ∀ i, rule v V A H J L χ₁ χ₂ Ψ₀ Q i (history I i) (I i))
    (htm : Terms (familyAt A H J L χ₁ χ₂ Ψ₀ I)) :
    let p := familyAt A H J L χ₁ χ₂ Ψ₀ I
    ∃ A₀ W, History v d D V p A₀ W ∧ ∀ i, Q i (prefixMap p i) (W i) (I i) := by
  let p := familyAt A H J L χ₁ χ₂ Ψ₀ I
  have hs (i) : Success v d D V H J Q i (prefixMap p i) (I i) := by
    have he := hq i
    unfold rule at he
    rw [fill_eq] at he
    exact he ⟨prefix_bound hd htm i,_,mul_pos ht.pos (hh.1 _),_,A.inner.stop,
      prefix_ring A hd hl ht hh hi i J L Ψ₀⟩
  choose F W hF hW using hs
  exact ⟨F,W,hF,hW⟩

theorem select (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hU : Reference v d D U) (hs : Start d U H l₀ Ψ₀ L γ)
    (hy : Corner.Near d d.p Y) (hr : ρ ∈ Ioo 0 d.r₀) (ht : PulseTests v χ₁ χ₂ d₀ J₂)
    (hV : Baseline v d D V) :
    ∃ A : Frame d D ρ, ∀ᶠ J in atTop, ∀ Q, Feasible d V J Q →
      ∃ I, StrictMono I ∧
        let p := familyAt A H J L χ₁ χ₂ Ψ₀ I
        Built d D U γ ρ Y p ∧ ∃ A₀ W, History v d D V p A₀ W ∧
          ∀ i, Q i (prefixMap p i) (W i) (I i) := by
  obtain ⟨A,hA⟩ := construct hv hd hl hU hs hy hr ht
  obtain ⟨a,b,hab⟩ := radii hd (χ₁ := χ₁) (χ₂ := χ₂) (fun χ h =>
    ⟨(ht.1 χ h).2.1,(ht.1 χ h).2.2.1⟩)
  refine ⟨A,?_⟩
  filter_upwards [hA] with J hJ Q hq
  obtain ⟨I,hi,he,hb⟩ := hJ _ (late_rule hv hd hl hV hs.down hq A L χ₁ χ₂ Ψ₀)
  obtain ⟨n,ε,hb'⟩ := hb.2.2
  exact ⟨I,hi,hb,selected_rule hd hl hs.down hab A hi he hb'.terms⟩


end Corner.FiniteMean
