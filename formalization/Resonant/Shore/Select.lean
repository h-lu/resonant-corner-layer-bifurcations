module
public import Resonant.Shore.Ratio

@[expose] public noncomputable section
namespace Corner.Shore
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten RefBuild Mobile Coast
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ} {S : Set (Data N)}
  {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside
variable {T : Collar d} {L : ∀ i, Collar (B i)} {u : ℕ → ℝ}


lemma radius_bound (hs : SmoothCompactData S) : ∃ C > 0, ∀ d ∈ S, d.r₀ ≤ C :=
  let ⟨C,hC,h⟩ := Mobile.bounded hs (F := fun d _ => d.r₀)
    (fun M _ _ _ _ _ => M.radius)
  ⟨C,hC,fun d hd =>
    let ⟨_,hy⟩ := (hs.1 _ hd).2.2.2.2.1
    h d hd _ hy.1⟩

lemma band_select (hs : SmoothCompactData S) (hb : ∀ i, B i ∈ S)
    (L : ∀ i, Collar (B i)) (hx : ∀ i, X i ∈ band (B i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ d ∈ S, ∃ T : Collar d, ∃ P Q,
      ∃ M : Motion atTop (B ∘ σ) d P Q, ∃ x ∈ band d,
        Path M (fun i => L (σ i)) T (X ∘ σ) x := by
  have ha (i) : X i ∈ region (L i) := (hx i).2.trans_lt (L i).radius
  let Y i := (L i).π (X i)
  let t i := (L i).ρ (X i)
  have hy (i) : Y i ∈ (B i).surface := foot_mem (ha i)
  have ht (i) : |t i| ≤ (B i).r₀ :=
    ((L i).local_info _ (ha i)).2.2.2.2.2.1.trans_le (hx i).2
  obtain ⟨σ,hσ,d,hd,P,Q,M,W,y,hw',hw,hu,he⟩ := Mobile.select hs hb (X := Y)
    (fun i => (hy i).1)
  have h₁ : Tendsto (Y ∘ σ) atTop (𝓝 y) :=
    (M.direct (.of_forall hw) hu 0).value.congr' (.of_forall he)
  have h₂ : y ∈ d.surface := by
    refine ⟨hw',tendsto_nhds_unique (M.gap (.of_forall hw) hu hw' 0).value ?_⟩
    exact tendsto_const_nhds.congr' (.of_forall fun i => by dsimp only; rw [he]; exact (hy _).2.symm)
  obtain ⟨C,_,hC⟩ := radius_bound hs
  obtain ⟨s,_,τ,hτ,ht'⟩ := (isCompact_Icc (a := -C) (b := C)).tendsto_subseq
    (x := t ∘ σ) (fun i => abs_le.mp ((ht _).trans (hC _ (hb _))))
  have hr : |s| ≤ d.r₀ := le_of_tendsto_of_tendsto ht'.abs (M.radius.comp hτ.tendsto_atTop)
    (.of_forall fun _ => ht _)
  obtain ⟨T⟩ := collar M.limit
  have hg := (infDist_le_dist_of_mem h₂).trans ((tube_distance M.limit h₂ s).trans_le hr)
  have hl : d.atR y s ∈ region T := hg.trans_lt T.radius
  obtain ⟨hr',hy'⟩ := T.inverse _ h₂ _ (hr.trans_lt T.radius)
  refine ⟨σ ∘ τ,hσ.comp hτ,d,hd,T,P ∘ τ,Q ∘ τ,M.reindex hτ.tendsto_atTop,
    d.atR y s,⟨subset_closure (T.local_info _ hl).1,hg⟩,fun _ => ha _,hl,?_,?_⟩
  · rw [hy']; exact h₁.comp hτ.tendsto_atTop
  rw [hr']; exact ht'

lemma band_bound (hs : SmoothCompactData S) {F : ∀ d : Data N, Collar d → Field N}
    (hf : ∀ {B : ℕ → Data N} {d P Q} {L : ∀ i, Collar (B i)} {T : Collar d}
      {X x} {M : Motion atTop B d P Q}, Path M L T X x →
      Tendsto (fun i => F (B i) (L i) (X i)) atTop (𝓝 (F d T x))) :
    ∃ C > 0, ∀ d ∈ S, ∀ T : Collar d, ∀ x ∈ band d, F d T x ≤ C := by
  by_contra! hn
  choose B hb L X hx hu using fun i : ℕ => hn (i+1) (by positivity)
  obtain ⟨σ,hσ,d,_,T,P,Q,M,x,_,H⟩ := band_select hs hb L hx
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hσ.tendsto_atTop
  obtain ⟨i,hi,he⟩ := (((hf H).eventually (Iio_mem_nhds (lt_add_one _))).and
    (ht.eventually (eventually_ge_atTop (F d T x)))).exists
  exact (hu (σ i)).not_ge (le_trans (le_of_lt hi) (add_le_add_left he 1))

end Corner.Shore
