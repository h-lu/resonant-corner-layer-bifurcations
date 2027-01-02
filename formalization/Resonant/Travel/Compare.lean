module
public import Resonant.Travel.Speed

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}

def Controls (v : Normal) (S : Set (Data N)) (U V : Refs N) (k : ℕ) : Prop :=
  ∀ {ι : Type} {R : Regime ι} {a : ℝ} {δ : Line} {B B' : ι → Base N} {D : ι → Set (E N)}
    {F G : ι → Family N} {r : ℝ} {f : Field N} {L : ℝ} {I : ι → ℕ} {α β : ι → ℝ}
    {Y W : ι → Field N}, Joined R v S U V a δ B B' D F G r f L I α β Y W →
    ∀ K : ℝ, ∀ᶠ i in R.l, AgreeModes (B i).d (B' i).d (tube B D r i)
      (Y i) (W i) k (R.h i ^ K)

lemma zero (v : Normal) (S : Set (Data N)) (U V : Refs N) : Controls v S U V 0 := by
  intro ι R a δ B B' D F G r f L I α β Y W H K
  filter_upwards [H.left.interior,H.right.interior,H.orientation,H.link.tubes,
    rapidly.mp (H.left.off H.link.pos) K,rapidly.mp (H.right.off H.link.pos) K,
    rapidly.mp H.small K] with i h₁ h₂ ho he hl hr hs
  refine ⟨h₁,h₂,ho.1,?_,?_,?_⟩ <;> intro x hx <;>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
  · exact hl x ⟨subset_closure hx.1,hx.2⟩
  · rw [he] at hx
    exact hr x ⟨subset_closure hx.1,hx.2⟩
  exact hs x hx

lemma Link.simple (H : Link R v S U V a δ B B' D F G r f)
    (hL : 0 < L) (hc : Controls v S U V k) (K : ℝ) :
    ∀ᶠ i in R.l, CompareSimple (B i).d (B' i).d (tube B D r i)
      (reference U B D i) (reference V B' D i) (F i (R.h i)) (G i (R.h i))
      (R.h i) (a/2) L k (R.h i^K) := by
  let A := fun i => {p : ℕ × ℝ × ℝ × Field N × Field N |
    Both (B i).d (B' i).d (R.h i) (F i (R.h i)) (G i (R.h i)) a L p.1 p.2.1 p.2.2.1 ∧
    Mode (B i).d (R.h i) (F i (R.h i)) p.2.1 p.2.2.2.1 ∧
    Mode (B' i).d (R.h i) (G i (R.h i)) p.2.2.1 p.2.2.2.2}
  have H' : Joined (across R A) v S U V a δ (B ∘ Prod.fst) (B' ∘ Prod.fst) (D ∘ Prod.fst)
      (F ∘ Prod.fst) (G ∘ Prod.fst) r f L
      (fun p => p.2.1) (fun p => p.2.2.1) (fun p => p.2.2.2.1)
      (fun p => p.2.2.2.2.1) (fun p => p.2.2.2.2.2) :=
    ⟨H.along A,hL,over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)⟩
  filter_upwards [over_iff.mp ((hc H' K).and (H'.speeds K)),H.select hL]
    with i hi hs j p q ho ho' hl hg
  have he := hs j p q ho ho' hl hg
  refine ⟨he.left.simple,he.right.simple,?_⟩
  intro u w hu hw
  exact hi (j,p,q,u,w) ⟨he,hu,hw⟩

lemma separated_same (hu : Same d u w) (hs : SeparatedAt d h u a L) :
    SeparatedAt d h w a L :=
  ⟨count_same hu hs.1,fun b ⟨ψ,hψ⟩ => hs.2 b ⟨ψ,mode_same (fun _ hx => (hu hx).symm) hψ⟩⟩

def CheckAt (d e : Data N) (D : Set (E N)) (U V : Refs N)
    (u w : Field N) (h a r L : ℝ) (k : ℕ) (K : ℝ) :=
  LowClose d e h u w (a/2) (h^K) ∧
    CompareSimple d e (band d D r) (U d D) (V e D) u w h (a/2) L k (h^K)

lemma CheckAt.replace {D : Set (E N)} (hi : CheckAt d e D U V f g h a r L k K)
    (hu : Same d u f) (hw : Same e w g) : CheckAt d e D U V u w h a r L k K := by
  have hu' : Same d f u := fun _ hx => (hu hx).symm
  have hw' : Same e g w := fun _ hx => (hw hx).symm
  constructor
  · intro j hj
    obtain ⟨l,m,hl,hm,he⟩ := hi.1 _ hj
    exact ⟨l,m,order_same hu' hl,order_same hw' hm,he⟩
  intro j l m hl hm hs ht
  obtain ⟨h₁,h₂,he⟩ := hi.2 _ _ _ (order_same hu hl) (order_same hw hm) hs
    (ht.imp (separated_same hu) (separated_same hw))
  refine ⟨count_same hu' h₁,count_same hw' h₂,fun Y W hy hψ => ?_⟩
  obtain ⟨ha,hb⟩ := he _ _ (mode_same hu hy) (mode_same hw hψ)
  exact ⟨ha,fun hU hV => hb (fun _ hx => (hu' hx).trans (hU hx))
    (fun _ hx => (hw' hx).trans (hV hx))⟩

end Corner.Travel
