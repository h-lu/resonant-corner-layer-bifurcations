module
public import Resonant.SingularPatch.Uniform

@[expose] public noncomputable section
namespace Corner.SingularPatch
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)
open RootMotion
variable {M : ℕ} {C₀ : ℝ} {V : ℝ × E k → Field N} {v : Normal}

def smoothAt (d : Data N) (U : Family N) (h : ℝ) :=
  ∀ y ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry U) (h,y)

lemma at_most_two {S : Set (E k)} {i : E k → Bool} (hi : InjOn i S) :
    S.Finite ∧ S.ncard ≤ 2 := by
  have hm : MapsTo i S univ := fun _ _ => mem_univ _
  exact ⟨finite_univ.of_injOn hm hi,
    (ncard_le_ncard_of_injOn i (fun _ _ => mem_univ _) hi).trans_eq (by simp)⟩

lemma mild (hd : Geometry d) (hf : SimpleFolds d)
    (hu : smoothAt d U (timeH H t))
    (hs : ∀ᶠ s in 𝓝 t, Patch d U χ H A M θ r o s) : Mild χ.G r t := by
  by_cases hc : clean χ.G r t
  · exact mild_of_clean hc
  have he : ∃ x ∈ zeros χ.G r t, ¬simple χ.G t x := by simpa [clean] using hc
  obtain ⟨x,hx,hn⟩ := he
  have h := hs.self_of_nhds
  let u := state U χ H (t,x)
  obtain ⟨ψ,hψ,ε,hε,δ,hδ,hi⟩ := binary hd.isOpen (hf.1 _ _ (h.singular hx hn)).1
  have hj (z : E N) (hz : z ∈ d.closed) := h.smooth hx hu hz
  have ha := uniform_close hd hε hj 2
  have hb := uniform_pair hd hδ hψ hj
  obtain ⟨D,hD,W,hW,hall⟩ := mem_nhds_prod_iff.mp (ha.and hb)
  refine ⟨W,fun y hy hm => ?_,?_⟩
  · rwa [h.coalesce hf hy hm hx hn]
  have ht : ContinuousAt (timeH H) t := by unfold timeH; fun_prop
  filter_upwards [hs,hD,ht.preimage_mem_nhds (ball_mem_nhds _ hε)] with s hs hD hst
  rw [cap,ite_eq_right hc]
  apply at_most_two (i := fun y => side (Pairing d ψ (state U χ H (s,y)-u)))
  intro y hy z hz he
  have h₁ := hall (show (s,y) ∈ D ×ˢ W from ⟨hD,hy.2⟩)
  have h₂ := hall (show (s,z) ∈ D ×ˢ W from ⟨hD,hz.2⟩)
  have hh : |timeH H s - timeH H t| < ε := by
    rw [← Real.dist_eq]
    exact hst
  exact hs.unique _ hy.1 _ hz.1 (hi _ hh _ (hs.layer _ hy.1).2.1.1 h₁.1 h₁.2
    _ (hs.layer _ hz.1).2.1.1 h₂.1 h₂.2 he)

lemma mild_interior (hd : Geometry d) (hf : SimpleFolds d)
    (hu : ∀ t ∈ timeBox H p, smoothAt d U (timeH H t))
    (hs : ∀ t ∈ timeBox H p, Patch d U χ H A M θ r o t)
    (ht : t ∈ Ioo (-(H^p)) (H^p)) : Mild χ.G r t := by
  apply mild hd hf (hu _ (Ioo_subset_Icc_self ht)) (χ := χ) (r := r) (A := A)
    (o := o) (M := M) (θ := θ)
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
  exact hs _ (Ioo_subset_Icc_self hs')

end Corner.SingularPatch
