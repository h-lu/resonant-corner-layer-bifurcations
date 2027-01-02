module
public import Resonant.Prescription.Transport

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


variable {F : ℝ → ℂ → ℂ}

lemma embeds_mul {u : ℝ → ℝ → Field N} {S A : Set (ℝ × ℝ)}
    (he : Embeds d A u)
    (hs : ∀ t, |t| < r → ContDiffAt ℝ ∞ w t ∧ 0 < w t)
    (hi : ∀ z ∈ S, |z.1| < r ∧ (z.1,w z.1 * z.2) ∈ A) :
    Embeds d S (fun t x => u t (w t * x)) := by
  obtain ⟨U,ho,ha,e,g,hg⟩ := he
  let G : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,w z.1 * z.2)
  let W := {z : ℝ × ℝ | |z.1| < r ∧ G z ∈ U}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hc : ContinuousAt G z := continuousAt_fst.prodMk
      ((((hs z.1 hz.1).1.continuousAt).comp continuousAt_fst).mul continuousAt_snd)
    exact inter_mem (continuousAt_fst.abs.eventually (gt_mem_nhds hz.1))
      (hc (ho.mem_nhds hz.2))
  refine ⟨W,hw,fun z hz => ⟨(hi z hz).1,ha (hi z hz).2⟩,e,fun z => g z / w z.1,?_⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  obtain ⟨h₁,⟨h₂,h₃⟩,h₄⟩ := hg _ hx
  obtain ⟨hs,hp⟩ := hs t ht
  have hd : ContDiffAt ℝ ∞ G (t,x) :=
    contDiffAt_fst.prodMk ((hs.comp (t,x) contDiffAt_fst).mul contDiffAt_snd)
  refine ⟨fun y hy => ⟨?_,(h₁ y hy).2⟩,⟨?_,?_⟩,?_⟩
  · exact (h₁ y hy).1.comp (f := fun z : (ℝ × ℝ) × E N => (G z.1,z.2)) ((t,x),y)
      ((hd.comp (f := Prod.fst) ((t,x),y) contDiffAt_fst).prodMk contDiffAt_snd)
  · exact h₂.div (hs.comp _ contDiffAt_fst) hp.ne'
  · exact (div_eq_iff hp.ne').mpr (h₃.trans (mul_comm _ _))
  intro y hy h
  exact mul_left_cancel₀ hp.ne' (h₄ (w t * y) hy.2 h)

lemma Scale.embeds (h : Scale χ r a c η δ ε) (hs : s < r)
    (he : Embeds d {z | |z.1| ≤ r ∧ z.2^2 = -χ.m z.1} χ.u) :
    Embeds d {z | |z.1| ≤ s ∧ root c η δ z.1 z.2} (chart χ F R c η δ).lift := by
  refine embeds_mul (w := multiplier χ c η δ) (r := r) he
    (fun _ ht => ⟨h.smooth ht.le,h.mpos ht.le⟩) ?_
  intro z hz
  have h₀ := hz.1.trans_lt hs
  exact ⟨h₀,h₀.le,(h.root_iff h₀.le).mpr hz.2⟩

end Corner.Prescription
