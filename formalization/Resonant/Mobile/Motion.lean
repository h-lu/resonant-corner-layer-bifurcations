module
public import Resonant.Mobile.Reverse

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}

/-- A single convergent family in the topology of SmoothCompactData. -/
structure Motion (l : Filter ι) (B : ι → Data N) (d : Data N)
    (P Q : ι → E N → E N) : Prop where
  limit : Geometry d
  valid : ∀ i, Geometry (B i)
  coord : ∀ i, Patch d (B i) (P i) (Q i)
  radius : Tendsto (fun i => (B i).r₀) l (𝓝 d.r₀)
  converge : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ i in l,
    (∀ j ≤ k, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j (P i - id) x‖ < ε) ∧
    Close d k ε ((B i).p ∘ P i) d.p ∧ Close d k ε ((B i).q ∘ P i) d.q

lemma extract {B : ℕ → Data N} (hs : SmoothCompactData S) (hb : ∀ i, B i ∈ S) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ d ∈ S, ∃ P Q, Motion atTop (B ∘ σ) d P Q := by
  obtain ⟨σ,hσ,d,hd,P,hP,hr,h⟩ := hs.2.2 B hb
  choose Q hQ using fun i => patch (hP i)
  exact ⟨σ,hσ,d,hd,P,Q,hs.1 _ hd,fun _ => hs.1 _ (hb _),hQ,hr,h⟩

namespace Motion
variable (M : Motion l B d P Q)
include M

lemma reindex {κ : Type} {l' : Filter κ} {s : κ → ι} (hs : Tendsto s l' l) :
    Motion l' (B ∘ s) d (P ∘ s) (Q ∘ s) :=
  ⟨M.limit,fun _ => M.valid _,fun _ => M.coord _,M.radius.comp hs,
    fun k ε hε => hs.eventually (M.converge k ε hε)⟩

lemma direct (hx : ∀ᶠ i in l, X i ∈ d.closed) (ht : Tendsto X l (𝓝 x)) (n : ℕ) :
    Tracks l X x n P id := by
  apply Tracks.near ht contDiffAt_id
  · exact hx.mono fun i hi => ⟨contDiffAt_id,((M.coord i).forward _ hi).1⟩
  intro j hj ε hε
  exact ((M.converge n ε hε).and hx).mono fun _ hi => hi.1.1 j hj _ hi.2

lemma inverse (hx : ∀ᶠ i in l, X i ∈ d.closed) (ht : Tendsto X l (𝓝 x)) (n : ℕ) :
    Tracks l (fun i => P i (X i)) x n Q id :=
  (M.direct hx ht n).reverse (Eventually.of_forall M.coord) (Eventually.of_forall M.valid) hx ht

lemma physical {G : ι → Field N} {g : Field N}
    (hx : ∀ᶠ i in l, X i ∈ d.closed) (ht : Tendsto X l (𝓝 x))
    (hx' : x ∈ d.closed) (hg : Smooth d.closed g) (hs : ∀ i, Smooth (B i).closed (G i))
    (hc : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ i in l, Close d k ε (G i ∘ P i) g) (n : ℕ) :
    Tracks l (fun i => P i (X i)) x n G g := by
  have hr := hx.mono fun i hi => (M.coord i).forward _ hi
  have hv := hr.mono fun i hi => hs i _ hi.2.1
  refine (M.direct hx ht n).push (Eventually.of_forall M.coord)
    (Eventually.of_forall M.valid) hx ht (Tracks.near ht (hg _ hx') ?_ ?_) hv
  · exact (hx.and (hv.and hr)).mono fun _ hi => ⟨hg _ hi.1,hi.2.1.comp _ hi.2.2.1⟩
  intro j hj ε hε
  exact ((hc n ε hε).and hx).mono fun _ hi => hi.1 _ hj _ hi.2

lemma mean (hx : ∀ᶠ i in l, X i ∈ d.closed) (ht : Tendsto X l (𝓝 x))
    (hx' : x ∈ d.closed) (n : ℕ) :
    Tracks l (fun i => P i (X i)) x n (fun i => (B i).p) d.p :=
  M.physical hx ht hx' M.limit.mean_smooth (fun i => (M.valid i).mean_smooth)
    (fun k ε hε => (M.converge k ε hε).mono fun _ hi => hi.2.1) n

lemma gap (hx : ∀ᶠ i in l, X i ∈ d.closed) (ht : Tendsto X l (𝓝 x))
    (hx' : x ∈ d.closed) (n : ℕ) :
    Tracks l (fun i => P i (X i)) x n (fun i => (B i).q) d.q :=
  M.physical hx ht hx' M.limit.gap_smooth (fun i => (M.valid i).gap_smooth)
    (fun k ε hε => (M.converge k ε hε).mono fun _ hi => hi.2.2) n

end Motion

end Corner.Mobile
