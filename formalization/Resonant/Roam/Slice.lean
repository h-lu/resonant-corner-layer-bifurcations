module
public import Resonant.Roam.State

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


lemma View.normal_zoom (V : View l P d a h y) (n : ℕ) :
    Germ l (fun _ => 0) 0 n (fun i z => (P i).normal (a i+h i • z))
      (fun _ => d.normal y) := by
  have hh := germ_zoom V.tend V.zero (tendsto_const_nhds (x := (0:E N))) n
  have hg := hh.follow (w := fun i => (P i).normal) (w₀ := d.normal) (by simpa using V.frame n)
  simpa using hg

lemma View.projecting (V : View l P d a h y) :
    Projecting l (fun _ => 0) 0 (fun i => plane (P i) (a i) (h i))
      (fun w => project d y w.2) := by
  intro v e he n
  have hi := Germ.id (n := n) ((tendsto_const_nhds (x := (0:E N))).prodMk_nhds he)
  have hl := hi.linear (ContinuousLinearMap.fst ℝ _ _)
  have hp := hi.linear (ContinuousLinearMap.snd ℝ _ _)
  have hk := (hl.follow (V.normal_zoom n)).point hp
  let π (w : E N × E N) := w.2 - (inner ℝ w.1 w.2) • w.1
  have H : ContDiff ℝ ∞ π := contDiff_snd.sub ((contDiff_fst.inner ℝ contDiff_snd).smul contDiff_fst)
  exact hk.follow (Germ.fixed (m₀ := π) hk.val
    (.of_forall fun _ => H.contDiffAt) H.contDiffAt)

structure Slice (l : Filter ι) (P : ι → Data N) (d : Data N) (a : ι → E N)
    (h : ι → ℝ) (y x : E N) (b : ι → E N) (r : ι → ℝ) (s : ℝ) : Prop where
  view : View l P d b h y
  level : Tendsto r l (𝓝 s)
  rep : ∀ᶠ i in l, (P i).atR (b i) (h i*r i) = a i + h i • x

lemma View.slice (V : View U P d a h y) (x : E N) :
    ∃ b r s, Slice U P d a h y x b r s := by
  let T (i : ι) := Classical.choice (collar (V.flow.valid i))
  let q := fun i => a i + h i • x
  let b := fun i => (T i).π (q i)
  let r := fun i => (T i).ρ (q i) / h i
  have hv : ∀ᶠ i in U, infDist (q i) (P i).surface < (T i).R := by
    filter_upwards [V.proximity ‖x‖,V.center] with i hi ha
    exact (infDist_le_dist_of_mem ha).trans_lt ((hi _ le_rfl).trans (T i).radius)
  have hr : ∀ᶠ i in U, r i ∈ Icc (-‖x‖) ‖x‖ := by
    filter_upwards [hv,V.pos,V.center] with i hi hh ha
    dsimp only [r]
    rw [Set.mem_Icc,← abs_le,abs_div,abs_of_pos hh,div_le_iff₀ hh,((T i).local_info _ hi).2.2.2.2.2.1]
    apply (infDist_le_dist_of_mem ha).trans
    dsimp only [q]
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_comm]
  obtain ⟨s,_,hs⟩ := cluster isCompact_Icc hr
  have hb : ∀ᶠ i in U, b i ∈ (P i).surface :=
    hv.mono fun i hi => ((T i).local_info _ hi).2.2.2.1
  have he : ∀ᶠ i in U, (P i).atR (b i) (h i*r i) = a i + h i • x := by
    filter_upwards [hv,V.pos] with i hi hh
    dsimp only [r]
    rw [mul_div_cancel₀ _ hh.ne']
    exact ((T i).local_info _ hi).2.2.2.2.1.symm
  obtain ⟨z,hz,ht⟩ := V.flow.surface hb
  have H : View U P d b h z := ⟨V.flow,hb,ht,hz,V.small⟩
  have he' : z = y := by
    have hh : Tendsto (fun i => (P i).atR (b i) (h i*r i)) U (𝓝 z) := by
      simpa [Data.atR] using ht.add ((V.zero.mul hs).smul H.normal)
    exact tendsto_nhds_unique (hh.congr' he) (V.moved tendsto_const_nhds)
  subst z
  exact ⟨b,r,s,H,hs,he⟩

end Corner.Roam
