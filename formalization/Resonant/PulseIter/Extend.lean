module
public import Resonant.PulseIter.Sum

@[expose] public noncomputable section
namespace Corner.PulseIter
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}

lemma lift_grade (hf : Grade K 1 n a f) (hc : IsClosed K)
    (hr : Ready (closure O) f) (he : LocalEq (O \ K) f 0) :
    Grade (closure O) 1 n a f := by
  induction n generalizing f with
  | zero =>
    refine ⟨hr,fun m => ?_⟩
    obtain ⟨C,hC,hb⟩ := hf.2 m
    refine ⟨C,hC,?_⟩
    filter_upwards [hb,hr,he,small] with h hb hr he hh e x hx
    by_cases hm : x ∈ K
    · exact hb e x hm
    have hv : f e 0 h x = 0 := by
      by_contra hn
      have hs := (at_x (slice (hr e 0 x hx))).continuousAt.eventually_ne hn
      obtain ⟨y,hy,hy',hn'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually
        ((hc.isOpen_compl.eventually_mem hm).and hs)).exists
      exact hn' (he e 0 y ⟨hy,hy'⟩).eq_of_nhds
    rw [hv,abs_zero]
    have := hh.1
    positivity
  | succ n ih =>
    refine ⟨ih hf.1 hr he,fun α => ih (hf.2 α) (hr.act α) ?_⟩
    have hb := he.act α
    rw [show act α (0 : Batch ι N) = 0 by
      rcases α with _|(_|i) <;> ext <;> simp [act,actD,NormalODE.df]] at hb
    exact hb

lemma supported (hf : Fast K ρ a f) (hz : Zone T K) (hv : Vanish (gap T K) f)
    (S : Set (E N)) : Uniform S a f := by
  have he : LocalEq (univ \ K) f 0 :=
    Eventually.of_forall fun _ e t _ hx => hv.germ (gap_open hz) (Or.inl ⟨trivial,hx.2⟩) e t
  have hr : Ready (closure (univ : Set (E N))) f := by
    filter_upwards [hf.ready,he] with h hh he e t x _
    by_cases hx : x ∈ K
    · exact hh e t x hx
    exact contDiffAt_const.congr_of_eventuallyEq (he e t x ⟨trivial,hx⟩)
  have ha : Uniform univ a f := by
    rw [← closure_univ]
    exact fun n => lift_grade (hf.plain n) hz.compact.isClosed hr he
  suffices ht : ∀ {f : Batch ι N} {n}, Grade univ 1 n a f → Grade S 1 n a f from
    fun n => ht (ha n)
  intro g n hg
  induction n generalizing g with
  | zero =>
    refine ⟨hg.1.mono fun _ hh e t x _ => hh e t x trivial,fun m => ?_⟩
    obtain ⟨C,hC,hb⟩ := hg.2 m
    exact ⟨C,hC,hb.mono fun _ hh e x _ => hh e x trivial⟩
  | succ _ ih => exact ⟨ih hg.1,fun α => ih (hg.2 α)⟩

lemma affine_bound (hp : PulseFlat.Flat d P) (hq : PulseFlat.Flat d Q) :
    Uniform d.closed 0 (affine P Q) := by
  intro n
  induction n generalizing P Q with
  | zero =>
    refine ⟨Eventually.of_forall (hp.affine_at hq),fun m => ?_⟩
    obtain ⟨C,hC,hh⟩ := hp.bound 0
    refine ⟨C,hC,Eventually.of_forall fun h e x hx => ?_⟩
    simpa [affine,Real.norm_eq_abs] using hh e x hx
  | succ n ih =>
    refine ⟨ih hp hq,fun α => ?_⟩
    rcases α with _|(_|i)
    · rw [affine_time]
      exact ih hq (flat_zero d)
    · rw [affine_log]
      exact zero_fast _ _ _ _
    exact (ih (hp.dir i) (hq.dir i)).congr (hp.affine_dir hq Subset.rfl i).symm


end Corner.PulseIter
