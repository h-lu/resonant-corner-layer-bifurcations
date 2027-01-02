module
public import Resonant.PulseLine.Select

@[expose] public noncomputable section
namespace Corner.PulseLine
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z X₁ : ℝ → X B} {G₁ : ℝ → Field N}

lemma translated (hs : History v d D V p A₀ W₀) (r : Controls)
    (ht : h ∈ Icc (p.H i/2) (2*p.H i)) :
    adjusted p d A₀ i r h - (p.dataAt d r).p = base V W₀ i r h - d.p := by
  rw [(hs.identity i ht r).eq_of_nhds]
  change V h + (total p r + W₀ i r h) - (d.p + total p r) = V h + W₀ i r h - d.p
  abel

lemma mode (hs : History v d D V p A₀ W₀) (r : Controls)
    (ht : h ∈ Icc (p.H i/2) (2*p.H i)) :
    Mode (p.dataAt d r) h (adjusted p d A₀ i r h) b ψ ↔
      Mode d h (base V W₀ i r h) b ψ := by
  have he (x : E N) := congrFun (translated hs r ht) x
  simp only [Pi.sub_apply] at he
  simp only [Mode,P,Lin,he]
  rfl

lemma count (hs : History v d D V p A₀ W₀) (r : Controls)
    (ht : h ∈ Icc (p.H i/2) (2*p.H i)) {S : Set ℝ} :
    Count (p.dataAt d r) h (adjusted p d A₀ i r h) S j ↔ Count d h (base V W₀ i r h) S j := by
  simp only [Count,mode hs r ht]
  rfl

lemma orient (ht : At B F h) (hm : Mode B.d h (F h) (level B F i h) ψ)
    (hr : Realizes B ψ w) (hp : 0 < cube B.d ψ) : Oriented B F h i w := by
  refine ⟨⟨?_,(pair_rep hr hr).trans hm.2.1⟩,hp.trans_eq (pair_cube hr).symm⟩
  rw [ht.potential,base_sample,← sample_of (classical_cont hm.1) hr]
  exact sample_fixed B ht.pos ht.field hm

variable (q₀ : Prepared B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
include q₀

lemma at_zero (s₀ : PulseChart.AtTime B p A₀ Ξ i r₀ T 0) :
    Mode B.d (p.H i) (base V W₀ i r₀ (p.H i)) ((Ξ i r₀).b 0) ((Ξ i r₀).ψ 0) := by
  apply (mode q₀.past r₀ (center_mem s₀.pos)).mp
  simpa only [time_zero] using s₀.frame.2.2.1

lemma identify (hu : Box r₀) (s₀ : PulseChart.AtTime B p A₀ Ξ i r₀ T 0) :
    let h := p.H i
    let X := Ξ i r₀
    X.b 0 = level B (base V W₀ i r₀) (J i) h ∧
    |X.b 0| ≤ precision p i ∧ norm₂ B.d (X.ψ 0 - p.Ψ i) ≤ precision p i ∧
    h^γ ≤ X.M₃ B.d 0 := by
  obtain ⟨φ,hφ⟩ := (q₀.data i hu).1
  have hψ := at_zero q₀ s₀
  have he : (Ξ i r₀).b 0 = level B (base V W₀ i r₀) (J i) (p.H i) := by
    by_contra hn
    have hg := hφ.margin.gap _ ⟨_,hψ⟩ hn
    linarith only [hg,s₀.center,hφ.margin.pos]
  have hr := read_sample B (classical_cont hφ.mode.1)
  have h₁ := orient hφ.reg hφ.mode hr ((Real.rpow_pos_of_pos s₀.pos _).trans_le hφ.lower)
  rw [he] at hψ
  have h₂ := orient (w := vectorAt B Ξ i r₀) hφ.reg hψ s₀.vec_real s₀.frame.2.2.2.2
  have hv := oriented_unique hφ.margin h₁ h₂
  refine ⟨he,he.symm ▸ hφ.small,?_,?_⟩
  · have hc : ClassicalField B.d (p.Ψ i) :=
      ((q₀.built.2.1.2.1.choose_spec.2 i).1).1
    have hz := read_sample B (classical_cont hc)
    rw [norm_eq (s₀.vec_real.sub hz)]
    have ho := hφ.near
    rw [norm_eq (hr.sub hz)] at ho
    change ‖emb B (vectorAt B Ξ i r₀ - _)‖ ≤ _
    rw [hv]
    exact ho
  · change p.H i ^ γ ≤ (Ξ i r₀).M₃ (p.dataAt B.d r₀) 0
    rw [← s₀.mass_eq]
    change _ ≤ moment (vectorAt B Ξ i r₀)
    rw [hv]
    exact hφ.lower.trans_eq (pair_cube hr).symm


end Corner.PulseLine
