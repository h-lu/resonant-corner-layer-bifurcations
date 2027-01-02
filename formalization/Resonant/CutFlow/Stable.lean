module
public import Resonant.CutFlow.Clear

@[expose] public noncomputable section
namespace Corner.CutFlow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Crossing
open ModeRank (Cut ListAt amount)
open BandTransfer (density_pos)
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U Y : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {S : Fin r → Levels} {F : Fin r → Traveling}
  {a b c h t K L ρ ε δ : ℝ} {I J : Set ℝ} {q : X B}
  {A : Cluster.Spectrum β U h} {A' : Cluster.Spectrum β Y t}

lemma Clear.compare (A : Cluster.Spectrum β U h) (A' : Cluster.Spectrum β Y t)
    (hl : ∀ i, A.val i ∈ Iio a → A.val i ≤ a - δ)
    (hu : ∀ i, A.val i ∉ Iio a → a + δ ≤ A.val i)
    (E : Transport β h A.base t A'.base q ρ) (hr : 0 < ρ)
    (he : ρ * ((a - δ) + ‖q‖) < a) (he' : ρ⁻¹ * (a + ‖-(ρ • q)‖) < a + δ) :
    count β Y t a = count β U h a := by
  obtain ⟨G⟩ := sublevel A a
  obtain ⟨G'⟩ := sublevel A' a
  exact le_antisymm
    (compare_families (OffCount.reverse E hr) (inv_pos.mpr hr)
      (fun _ hi => le_of_lt hi) hu he' G' G)
    (compare_families E hr hl (fun _ hi => not_lt.mp hi) he G G')

lemma Clear.stable (G : Clear β U h a) (hs : Interval B U ε) (hh : h ∈ Ioo 0 ε) :
    ∀ᶠ t in 𝓝 h, count β U t a = count β U h a := by
  obtain ⟨A⟩ := Cluster.spectrum β hh.1 (hs _ hh).field
  obtain ⟨δ,hδ,hl,hu⟩ := G.space A
  let y (t : ℝ) := h^2 • (β.square * (potential B U t - potential B U h))
  have hρ : Tendsto (ratio h) (𝓝 h) (𝓝 1) := by
    have he : ratio h h = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hh.1.ne')
    rw [← he]
    exact (show ContinuousAt (ratio h) h by unfold ratio; fun_prop)
  have hy : Tendsto y (𝓝 h) (𝓝 0) := by
    obtain ⟨p,hp,_⟩ := hs.derivative hh
    have ht : Tendsto (potential B U) (𝓝 h) (𝓝 (potential B U h)) :=
      hp.hasDerivAt.continuousAt
    simpa [y] using (tendsto_const_nhds (x := h^2)).smul
      ((tendsto_const_nhds (x := β.square)).mul
      (ht.sub (tendsto_const_nhds (x := potential B U h))))
  have h₁ := hρ.mul ((tendsto_const_nhds (x := a-δ)).add hy.norm)
  have h₂ := (hρ.inv₀ one_ne_zero).mul
    ((tendsto_const_nhds (x := a)).add (hρ.smul hy).neg.norm)
  filter_upwards [isOpen_Ioo.eventually_mem hh,hρ.eventually (lt_mem_nhds zero_lt_one),
    h₁.eventually (gt_mem_nhds (show 1*(a-δ+‖(0:X B)‖) < a by simp [hδ])),
    h₂.eventually (gt_mem_nhds (show (1:ℝ)⁻¹*(a+‖-((1:ℝ) • (0:X B))‖) < a+δ by simp [hδ]))]
    with t ht hr h₁' h₂'
  obtain ⟨A'⟩ := Cluster.spectrum β ht.1 (hs _ ht).field
  have E := transport β hh.1 ht.1 A.base A'.base
  have he : perturb β h A.base t A'.base = y t := by
    rw [perturb,A.ref_eq (hs _ hh),A'.ref_eq (hs _ ht),pot_eq (hs _ hh),pot_eq (hs _ ht)]
  rw [he] at E
  exact Clear.compare A A' hl hu E hr h₁' h₂'

end Corner.CutFlow
