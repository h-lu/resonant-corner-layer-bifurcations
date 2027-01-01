module
public import Resonant.Reference.Polynomial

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

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}

/-- Transfer to boundary jets by continuity from points with equal germs. -/
def DenseEq (K : Set (E N)) (f g : Family N) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, (h,x) ∈
    closure {z | joint f =ᶠ[𝓝 z] joint g}

lemma dense_open (hs : K ⊆ closure O) (ho : IsOpen O)
    (he : ∀ h > 0, ∀ x ∈ O, f h x = g h x) : DenseEq K f g := by
  filter_upwards [small] with h hh x hx
  have hm : (h,x) ∈ closure (Ioi (0:ℝ) ×ˢ O) := by
    rw [closure_prod_eq]
    exact ⟨subset_closure hh.1,hs hx⟩
  exact closure_mono (fun z hz => ((isOpen_Ioi.prod ho).eventually_mem hz).mono
    fun w hw => he _ hw.1 _ hw.2) hm

lemma DenseEq.act (h : DenseEq K f g) (o : Option (Fin N)) :
    DenseEq K (actD o f) (actD o g) := by
  filter_upwards [h] with t ht x hx
  refine closure_mono ?_ (ht _ hx)
  intro z hz
  exact Filter.EventuallyEq.eventuallyEq_nhds
    (show joint f =ᶠ[𝓝 z] joint g from hz) |>.mono fun w hw =>
      act_congr (h := w.1) (x := w.2) hw _

lemma DenseEq.values (h : DenseEq K f g) (hf : Nice K f) (hg : Nice K g) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ K, f t x = g t x := by
  filter_upwards [h,hf,hg] with t ht hf hg x hx
  let D := {z | joint f =ᶠ[𝓝 z] joint g}
  have he : ∀ y ∈ D, joint f y = joint g y := fun _ hy =>
    (show joint f =ᶠ[𝓝 _] joint g from hy).eq_of_nhds
  have hu := (hf x hx).continuousAt.continuousWithinAt (s := D)
  have hv := (hg x hx).continuousAt.continuousWithinAt (s := D)
  change joint f (t,x) = joint g (t,x)
  exact le_antisymm (hu.closure_le (ht _ hx) hv (fun y hy => (he y hy).le))
    (hv.closure_le (ht _ hx) hu (fun y hy => (he y hy).ge))

lemma Stage.extend (hf : Stage K L k a f) (hg : Nice K g) (h : DenseEq K f g) :
    Stage K L k a g := by
  induction k generalizing f g a with
  | zero =>
    obtain ⟨C,hC,ht⟩ := hf.2
    refine ⟨hg,C,hC,?_⟩
    filter_upwards [ht,h.values hf.1 hg] with t ht he x hx
    rw [← he x hx]
    exact ht _ hx
  | succ k ih =>
    exact ⟨ih hf.1 hg h,fun o => ih (hf.2 o) (hg.act o) (h.act o)⟩

lemma Est.extend (hf : Est K L a f) (hg : Nice K g) (h : DenseEq K f g) :
    Est K L a g := fun k => (hf k).extend hg h

lemma Est.from_open (hf : Est K L a f) (hg : Nice K g)
    (hs : K ⊆ closure O) (ho : IsOpen O)
    (he : ∀ h > 0, ∀ x ∈ O, f h x = g h x) : Est K L a g :=
  hf.extend hg (dense_open hs ho he)


lemma Est.normalized (hf : Est K L a f) : Est K L (a-2) (fun h x => f h x / h^2) := by
  refine (hf.times (hpwr_est K L (-2)) (c := a-2) (by linarith)).congr
    (near_on (subset_univ _) isOpen_univ fun h hh x _ => ?_)
  rw [hpwr,Real.rpow_neg hh.le,Real.rpow_two,div_eq_mul_inv]

lemma Est.pde (hf : Est K L 0 f) (hl : 0 ≤ L) (hL : L ≤ 3/2) (hc : IsCompact K)
    (hp : Smooth K d.p) (hq : Smooth K d.q) :
    Est K L 0 (fun h => F d h (f h)) := by
  have hA := hf.sub ((fixed_est hc hp).loss hl)
  have hB := (fixed_est hc hq).loss hl
  refine (((pow_est K L 3).neg.times hf.lap (c := 0) (by push_cast; linarith)).plus
    (hA.times hA (by simp))).minus (hB.times hB (by simp)) |>.congr
      (near_on (subset_univ _) isOpen_univ fun _ _ _ _ => ?_)
  simp [fixed,F,sq]

end Corner.RefBuild
