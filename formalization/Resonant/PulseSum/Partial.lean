module
public import Resonant.PulseSum.Selection

@[expose] public noncomputable section
namespace Corner.PulseSum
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
variable {F G : ℕ → Batch ι N} {θ : Line} {m : ℕ} {δ : ℕ → ℝ}

open Finset

def assemble (θ : Line) (δ : ℕ → ℝ) (F : ℕ → Batch ι N) : Batch ι N :=
  fun e t h x => F 0 e t h x + ∑' i, terms θ δ F i e t h x

def matchAt (h : ℝ) (f g : Batch ι N) := ∀ e t, f e t h = g e t h

lemma germ (he : ∀ᶠ r in 𝓝 h, matchAt r f g) : PulseBatch.Same K h f g := by
  intro e t x hx
  have hc : ContinuousAt (fun z : Point N => z.1.2) ((t,h),x) := continuousAt_fst.snd
  exact (hc.eventually he).mono fun z hz => congrFun (hz e z.1.1) z.2

lemma Choice.finite (hc : Choice K ρ F θ δ) (hh : 0 < h) :
    ∀ᶠ m in atTop, ∀ᶠ r in 𝓝 h, matchAt r (assemble θ δ F)
      (F 0 + ∑ i ∈ range m, terms θ δ F i) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hc.shrinks.eventually (gt_mem_nhds (half_pos hh)))
  filter_upwards [eventually_ge_atTop n] with m hm
  filter_upwards [lt_mem_nhds (half_lt_self hh)] with r hr e t
  funext x
  simp only [assemble,Pi.add_apply,Finset.sum_apply]
  rw [tsum_eq_sum (s := range m)]
  intro i hi
  have hv : δ i < r := lt_trans (hn _ (hm.trans (not_lt.mp (mt mem_range.mpr hi)))) hr
  have he : 1 ≤ |r / δ i| :=
    ((one_le_div (hc.radii i).1).mpr hv.le).trans (le_abs_self _)
  simp [terms,term,PulseBatch.lift,taper,cut_off hc.cut he]

lemma Choice.partial_sum (hc : Choice K ρ F θ δ) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), matchAt h (F 0 + ∑ i ∈ range k, terms θ δ F i) (F k) := by
  induction k with
  | zero => simp [matchAt]
  | succ k ih =>
    have he : Tendsto (fun h : ℝ => h / δ k) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuousAt_id (x := (0:ℝ))).div_const (δ k)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [ih,he.eventually hc.cut.2.2.1] with h hp hh e t
    rw [sum_range_succ,← add_assoc,Pi.add_apply,Pi.add_apply,Pi.add_apply,hp e t]
    ext x
    simp [terms,term,PulseBatch.lift,taper,hh]

lemma Choice.tail (hc : Choice K ρ F θ δ) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ m in atTop, PulseBatch.Same K h
      (∑ i ∈ Finset.Ico k m, terms θ δ F i) (assemble θ δ F - F k) := by
  obtain ⟨b,hb,he⟩ := (nhdsGT_basis 0).mem_iff.mp (hc.partial_sum k)
  filter_upwards [Ioo_mem_nhdsGT hb] with h hh
  filter_upwards [hc.finite hh.1,eventually_ge_atTop k] with m hm hk
  rw [sum_Ico_eq_sub _ hk]
  apply germ
  filter_upwards [isOpen_Ioo.eventually_mem hh,hm] with t ht ht' e s
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,
    ← he ht e s,ht' e s]
  simp only [Pi.add_apply,add_sub_add_left_eq_sub]


end Corner.PulseSum
