module
public import Resonant.SliceForm.Result
public import Resonant.Passage.Selection

@[expose] public noncomputable section
namespace Corner.PulsePrep
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside Annulus FiniteMean Passage Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η χ₁ χ₂ G F : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ} {Y : Set (Field N)}
  {p : Pulses N} {A₀ W : Past N} {T : Collar d} {B K M R δ : ℝ} {i k n j : ℕ}

/-- The original eigenfunctions, limit speed and two test fields are selected
on the same sequence as the past approximations. -/
structure Stage (v : Normal) (d : Data N) (D : Set (E N)) (U V : Family N)
    (γ ρ : ℝ) (Y : Set (Field N)) (p : Pulses N) (a d₀ J₂ : ℝ) (A₀ W : Past N) : Prop where
  baseline : Baseline v d D V
  built : Built d D U γ ρ Y p
  tests : PulseTests v p.χ₁ p.χ₂ d₀ J₂
  positive : 0 < a
  range : AlphaRange v d D a
  limit : RateLimit d U p.H p.Ψ a
  trials : ∃ A : Frame d D ρ,
    (∀ i, p.e i = A.first p.χ₁ (p.H i) (p.Ψ i)) ∧
    (∀ i, p.f i = A.second p.χ₂ (p.H i))
  past : History v d D V p A₀ W

theorem choose_stage (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hne : D.Nonempty) (hu : Reference v d D U) (hm : Isolated d U H L γ 2)
    (hy : Corner.Near d d.p Y) (hr : ρ ∈ Ioo 0 d.r₀) :
    ∃ V a d₀ J₂ χ₁ χ₂, Baseline v d D V ∧ PulseTests v χ₁ χ₂ d₀ J₂ ∧
      ∃ I₀ : ℕ → ℕ, StrictMono I₀ ∧ ∃ l Ψ, Start d U (H ∘ I₀) l Ψ L γ ∧
      ∀ᶠ J in atTop, ∀ Q, Feasible d V J Q →
      ∃ I : ℕ → ℕ, StrictMono I ∧ ∃ p A₀ W,
        p.H = H ∘ (I₀ ∘ I) ∧ p.L = L ∧ p.J = J ∧ p.χ₁ = χ₁ ∧ p.χ₂ = χ₂ ∧ p.Ψ = Ψ ∘ I ∧
        Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W ∧ ∀ i, Q i (prefixMap p i) (W i) (I i) := by
  obtain ⟨χ₁,χ₂,d₀,J₂,ht⟩ := Pulse.tests hv
  obtain ⟨V,hV⟩ := baseline hv hd hl
  obtain ⟨a,ha,hz,I₀,hI₀,l,Ψ,hs,_,A,hA⟩ := centered hv hd hl hne hu hm hy hr ht hV
  have hrg := hz (necessary (referenceSpeed v hv d hd D hl hne U hu))
  refine ⟨V,a,d₀,J₂,χ₁,χ₂,hV,ht,I₀,hI₀,l,Ψ,hs,?_⟩
  filter_upwards [hA] with J hJ Q hQ
  obtain ⟨I,hI,hH,hlim,hb,A₀,W,hh,he⟩ := hJ Q hQ
  exact ⟨I,hI,familyAt A (H ∘ I₀) J L χ₁ χ₂ Ψ I,A₀,W,hH,rfl,rfl,rfl,rfl,rfl,
    ⟨hV,hb,ht,ha,hrg,hlim,⟨A,fun _ => rfl,fun _ => rfl⟩,hh⟩,he⟩



namespace Stage
variable (q : Stage v d D U V γ ρ Y p a d₀ J₂ A₀ W)
include q

lemma start (hL : 0 < p.L) (hγ : 0 < γ) : ∃ l, Start d U p.H l p.Ψ p.L γ := by
  obtain ⟨l,hf,hm⟩ := q.built.2.1.2.1
  exact ⟨l,q.built.1,hL,hγ,hf,Eventually.of_forall hm⟩

lemma errors (hd : Geometry d) (hl : Label d D) (hr : ρ < d.r₀) :
    FrozenError p d A₀ ∧
    (∀ i r, Box r → Reference v (p.earlier d r i) D (A₀ i r) ∧
      (∀ s, Box s → (∀ j < i, r j = s j) → A₀ i r = A₀ i s)) ∧
    CompactData d (dataSet p d) ∧ BoundedDirections d (directions p d) ∧
    (∀ r u, Box r → Box u → ∀ t,
      p.dataAt d (move r u t) = vary (p.dataAt d r) ((p.dataAt d u).p - d.p) t) ∧
    ∀ i, ∀ h ∈ Icc (p.H i/2) (2*p.H i), ∀ r, Box r →
      RegularReferenceAt (p.earlier d r i) (A₀ i r) h ∧
      RegularReferenceAt (p.dataAt d r) (adjusted p d A₀ i r) h := by
  obtain ⟨hh,hf,n,ε,hb⟩ := q.built
  refine ⟨q.past.frozen hd hh hb,fun i r _ => ⟨(q.past.earlier i r).1,
    fun s _ => (q.past.earlier i r).2 s⟩,compact_data hd hf,hb.terms.bounded d,
    fun _ _ hu hw => hb.terms.line d hu hw,?_⟩
  exact fun i _ ht _ hu => q.past.regular hd hl hr hf hb.terms i ht hu

end Stage


end Corner.PulsePrep
