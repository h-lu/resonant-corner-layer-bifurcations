module
public import Resonant.Reference.Boundary

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
variable {A₁ A₂ G : ℕ → Family N} {D : Set (E N)} {H : Coeff N}

variable {u w : Family N}

lemma Near.sub (he : Near K f g) (he' : Near K u w) :
    Near K (f-u) (g-w) := by
  filter_upwards [he,he'] with _ he he' x hx
  exact (he x hx).sub (he' x hx)

lemma Near.refl (K : Set (E N)) (f : Family N) : Near K f f :=
  Eventually.of_forall fun _ _ _ => EventuallyEq.rfl

lemma Near.residual (he : Near K f g) (d : Data N) :
    Near K (Corner.residual d f) (Corner.residual d g) := by
  filter_upwards [he] with h hh x hx
  filter_upwards [(hh _ hx).eventuallyEq_nhds] with ⟨t,y⟩ ht
  have he' : f t =ᶠ[𝓝 y] g t := ht.comp_tendsto
    (continuousAt_const.prodMk_nhds continuousAt_id)
  change Corner.residual d f t y = Corner.residual d g t y
  rw [Corner.residual,Corner.residual,F,F,Lap,Lap,
    (InnerProductSpace.laplacian_congr_nhds he').eq_of_nhds,he'.eq_of_nhds]

lemma Controlled.congr (h : Controlled d K L A₁) (he : ∀ i, Near K (A₁ i) (A₂ i)) :
    Controlled d K L A₂ := fun i =>
  ⟨(h i).1.congr (he i),(h i).2.1.congr ((he i).residual d),
    (h i).2.2.congr ((he _).sub (he _))⟩

lemma Controlled.loss (h : Controlled d K L A₁) (hl : L ≤ a) : Controlled d K a A₁ :=
  fun i => ⟨(h i).1.loss hl,(h i).2.1.loss hl,(h i).2.2.loss hl⟩

lemma Controlled.join (h : Controlled d K L A₁) (g : Controlled d S L A₁) :
    Controlled d (K ∪ S) L A₁ :=
  fun i => ⟨(h i).1.join (g i).1,(h i).2.1.join (g i).2.1,(h i).2.2.join (g i).2.2⟩

lemma Controlled.restrict (h : Controlled d K L A₁) (hs : S ⊆ K) : Controlled d S L A₁ :=
  fun i => ⟨(h i).1.restrict hs,(h i).2.1.restrict hs,(h i).2.2.restrict hs⟩

def splice (p : Field N) (f g : Family N) : Family N := g + fixed p * (f-g)

lemma splice_increment (hp : Est K L 0 (fixed p))
    (hf : Est K L a (f-g)) (hu : Est K L a (u-w)) :
    Est K L a (splice p f u - splice p g w) := by
  have he := hu.add ((hp.mul (hf.sub hu)).lower (b := a) (by simp))
  refine he.congr (near_on (subset_univ _) isOpen_univ fun _ _ _ _ => ?_)
  simp only [splice,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  ring

lemma match_control (hd : Geometry d) (hk : K ⊆ off d) (hc : IsCompact K) (hp : Smooth K p)
    (h1 : Controlled d K 0 A₁) (h2 : Controlled d K 0 A₂)
    (h3 : ∀ l, Est K 0 3 (A₁ l - fixed d.m))
    (h4 : ∀ l, Est K 0 3 (A₂ l - fixed d.m)) :
    Controlled d K 0 (fun l => splice p (A₁ l) (A₂ l)) ∧
    ∀ l, Est K 0 3 (splice p (A₁ l) (A₂ l) - fixed d.m) := by
  have ht := fixed_est hc hp
  have hdiff (l : ℕ) := compare_outer hc (d := d) (k := l)
    (fun _ hx => hd.gap_smooth _ (hk hx).1) (fun _ hx => (hk hx).2) (h2 l).1 (h1 l).1
    ((h3 l).lower (by norm_num)) ((h4 l).lower (by norm_num)) (h1 l).2.1 (h2 l).2.1
  constructor
  · intro l
    have hh : Est K 0 (l+1) (splice p (A₁ l) (A₂ l) - A₂ l) := by
      rw [splice,add_sub_cancel_left]
      exact (ht.mul (hdiff l)).lower (by simp)
    have he := (h2 l).1.add (hh.lower (by positivity : 0 ≤ (l:ℝ)+1))
    rw [add_sub_cancel] at he
    refine ⟨he,?_,splice_increment ht (h1 l).2.2 (h2 l).2.2⟩
    have hr := residual_change (d := d) hc (fun _ hx => hd.mean_smooth _ (hk hx).1)
      le_rfl (by norm_num) (h2 l).1 he hh
    rw [← sub_add_cancel (Corner.residual d (splice p (A₁ l) (A₂ l))) (Corner.residual d (A₂ l))]
    exact (hr.lower (by linarith)).add (h2 l).2.1
  intro l
  simpa [splice] using splice_increment ht (h3 l) (h4 l)

end Corner.RefBuild
